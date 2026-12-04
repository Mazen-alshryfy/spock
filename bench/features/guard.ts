import { execFile, spawn } from 'node:child_process';
import { closeSync, mkdirSync, openSync, unlinkSync, writeFileSync } from 'node:fs';
import { homedir } from 'node:os';
import { dirname, join } from 'node:path';
import { StringDecoder } from 'node:string_decoder';

export interface Limits {
  timeoutMs: number;
  rssMiB: number;
  outputBytes: number;
}

interface Run {
  code: number | null;
  stdout: string;
  stderr: string;
  wallMs: number;
  /** Sum of group RSS at the highest sample (including shared pages), not a hard cap.
   * Null if the tool finished before any successful sample. */
  peakSampledRssMiB: number | null;
  stopped: string | null;
}

const SAMPLE_MS = 200;
const groups = new Set<() => void>();
let unlock: (() => void) | undefined;
let listening = false;

function cleanup() {
  // Send SIGKILL to all active groups before releasing the benchmark slot.
  for (const kill of groups) kill();
  unlock?.();
}

function interrupt(code: number) {
  try {
    cleanup();
  } finally {
    process.exit(code);
  }
}

const onInt = () => interrupt(130);
const onTerm = () => interrupt(143);

function updateHandlers() {
  const needed = groups.size > 0 || unlock !== undefined;
  if (needed === listening) return;
  listening = needed;
  if (needed) {
    process.on('exit', cleanup);
    process.on('SIGINT', onInt);
    process.on('SIGTERM', onTerm);
  } else {
    process.off('exit', cleanup);
    process.off('SIGINT', onInt);
    process.off('SIGTERM', onTerm);
  }
}

/** One active feature benchmark per user, independent of the checkout or SPOCK_CACHE_DIR.
 * SIGKILL or power loss may leave a lock. Verify the owner is stopped before manual removal. */
export async function exclusive<T>(task: () => Promise<T>): Promise<T> {
  const path = join(homedir(), '.cache', 'spock', 'feature-bench.lock');
  const busy = () => new Error(`feature benchmark lock is busy: ${path} (not removed automatically)`);
  if (unlock) throw busy();
  mkdirSync(dirname(path), { recursive: true });
  let fd: number;
  try {
    fd = openSync(path, 'wx', 0o600);
  } catch (error) {
    if ((error as NodeJS.ErrnoException).code === 'EEXIST') {
      throw busy();
    }
    throw error;
  }
  const release = () => {
    if (unlock !== release) return;
    unlock = undefined;
    try {
      unlinkSync(path);
    } finally {
      closeSync(fd);
      updateHandlers();
    }
  };
  unlock = release;
  updateHandlers();
  try {
    writeFileSync(fd, `${process.pid}\n`);
    return await task();
  } finally {
    release();
  }
}

function groupRssMiB(pgid: number, signal: AbortSignal): Promise<number | null> {
  // BSD and procps both report KiB in RSS. Inspect all PIDs to include grandchildren,
  // not just the leader; do not carry the comparator's PATH or locale into ps.
  return new Promise((resolve, reject) => {
    execFile('/bin/ps', ['-ax', '-o', 'pgid=', '-o', 'rss='], {
      signal, env: { ...process.env, LC_ALL: 'C' }, timeout: 2_000, maxBuffer: 4 * 1024 * 1024,
    }, (err, stdout) => {
      if (err) return reject(err);
      let kib = 0;
      let found = false;
      for (const row of stdout.trim().split('\n')) {
        const match = /^\s*(\d+)\s+(\d+)\s*$/.exec(row);
        if (!match) return reject(new Error(`unrecognized ps row: ${row}`));
        if (Number(match[1]) !== pgid) continue;
        kib += Number(match[2]);
        found = true;
      }
      resolve(found ? kib / 1024 : null);
    });
  });
}

/** Run a trusted local tool in a fresh POSIX group. Descendants must stay in that group.
 * Wall and combined output are capped; sampled RSS can miss short-lived peaks. */
export async function guarded(
  bin: string, args: string[], cwd: string, env: NodeJS.ProcessEnv, limits: Limits,
): Promise<Run> {
  if (!Number.isSafeInteger(limits.timeoutMs) || limits.timeoutMs <= 0 || limits.timeoutMs > 2 ** 31 - 1
      || !Number.isFinite(limits.rssMiB) || limits.rssMiB <= 0
      || !Number.isSafeInteger(limits.outputBytes) || limits.outputBytes < 0) {
    throw new RangeError('invalid benchmark resource limits');
  }
  const start = performance.now();
  const child = spawn('/usr/bin/nice', ['-n', '10', bin, ...args], {
    cwd, env, detached: true, stdio: ['ignore', 'pipe', 'pipe'],
  });
  return new Promise((resolve) => {
    let stopped: string | null = null;
    let peakSampledRssMiB: number | null = null;
    let end: number | null = null;
    let remaining = limits.outputBytes;
    const stdout: Buffer[] = [];
    const stderr: Buffer[] = [];
    const sampling = new AbortController();
    let inSample = false;
    let groupClosed = false;

    const kill = () => {
      if (child.pid === undefined || groupClosed) return;
      try {
        process.kill(-child.pid, 'SIGKILL');
      } catch (error) {
        if ((error as NodeJS.ErrnoException).code !== 'ESRCH') {
          stopped ??= `could not kill process group: ${String(error)}`;
          child.kill('SIGKILL');
        }
      }
    };
    const stop = (reason: string) => {
      stopped ??= reason;
      sampling.abort();
      kill();
    };
    const collect = (chunks: Buffer[], bytes: Buffer) => {
      if (bytes.length <= remaining) {
        chunks.push(bytes);
        remaining -= bytes.length;
      } else {
        if (remaining !== 0) chunks.push(Buffer.from(bytes.subarray(0, remaining)));
        remaining = 0;
        stop(`output exceeded ${limits.outputBytes} bytes`);
      }
    };
    groups.add(kill);
    updateHandlers();
    child.stdout.on('data', (bytes: Buffer) => collect(stdout, bytes));
    child.stderr.on('data', (bytes: Buffer) => collect(stderr, bytes));
    child.on('error', (error) => stop(`spawn failed: ${error.message}`));
    child.stdout.on('error', (error) => stop(`stdout failed: ${error.message}`));
    child.stderr.on('error', (error) => stop(`stderr failed: ${error.message}`));

    const timeout = setTimeout(() => stop(`wall time exceeded ${limits.timeoutMs} ms`), limits.timeoutMs);
    const interval = setInterval(async () => {
      if (child.pid === undefined || inSample || sampling.signal.aborted) return;
      inSample = true;
      try {
        const rss = await groupRssMiB(child.pid, sampling.signal);
        if (sampling.signal.aborted || rss === null) return;
        peakSampledRssMiB = Math.max(peakSampledRssMiB ?? 0, rss);
        if (rss > limits.rssMiB) stop(`sampled group RSS exceeded ${limits.rssMiB} MiB`);
      } catch (error) {
        if (!sampling.signal.aborted) stop(`RSS sampling failed: ${String(error)}`);
      } finally {
        inSample = false;
      }
    }, SAMPLE_MS);

    child.once('exit', (_code, signal) => {
      end = performance.now();
      if (signal !== null) stopped ??= `tool terminated by ${signal}`;
      clearTimeout(timeout);
      sampling.abort();
      // A leader can exit while descendants still hold one or both output pipes open.
      kill();
      groupClosed = true;
      groups.delete(kill);
      updateHandlers();
    });
    child.once('close', (code) => {
      const wallMs = (end ?? performance.now()) - start;
      clearTimeout(timeout);
      clearInterval(interval);
      sampling.abort();
      groups.delete(kill);
      updateHandlers();
      const decode = (chunks: Buffer[]) => {
        const decoder = new StringDecoder('utf8');
        const text = decoder.write(Buffer.concat(chunks));
        // Do not emit a partial UTF-8 codepoint at a capped stream boundary.
        return remaining === 0 && stopped?.startsWith('output exceeded') ? text : text + decoder.end();
      };
      resolve({ code, stdout: decode(stdout), stderr: decode(stderr), wallMs, peakSampledRssMiB, stopped });
    });
  });
}
