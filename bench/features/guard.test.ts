import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import { once } from 'node:events';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import test from 'node:test';
import { setTimeout as delay } from 'node:timers/promises';
import { guarded } from './guard.ts';

const limits = { timeoutMs: 3_000, rssMiB: 1024, outputBytes: 4096 };
const options = { skip: process.platform === 'win32', timeout: 6_000 };

function shell(script: string, overrides = {}) {
  return guarded('/bin/sh', ['-c', script], process.cwd(), process.env, { ...limits, ...overrides });
}

function running(pid: number): boolean {
  // A killed orphan can temporarily remain a zombie; it no longer executes or holds pipes.
  const stat = spawnSync('/bin/ps', ['-p', String(pid), '-o', 'stat='], { encoding: 'utf8' });
  return stat.status === 0 && !!stat.stdout.trim() && !stat.stdout.trim().startsWith('Z');
}

async function waitFor(ready: () => boolean) {
  const until = performance.now() + 2_000;
  while (!ready()) {
    assert.ok(performance.now() < until, 'condition did not become ready');
    await delay(20);
  }
}

test('preserves exit code and both streams on normal completion', options, async () => {
  const run = await shell('printf out; printf err >&2; exit 4', { outputBytes: 6 });
  assert.equal(run.code, 4);
  assert.equal(run.stdout, 'out');
  assert.equal(run.stderr, 'err');
  assert.equal(run.stopped, null);
  assert.ok(run.wallMs >= 0);
});

test('caps combined stdout and stderr, not each stream in isolation', options, async () => {
  const run = await shell('printf 12345; printf 67890 >&2; sleep 10', { outputBytes: 7 });
  assert.match(run.stopped ?? '', /output exceeded 7 bytes/);
  assert.equal(Buffer.byteLength(run.stdout) + Buffer.byteLength(run.stderr), 7);
});

test('timeout kills descendants that still hold the leader’s output pipes', options, async () => {
  const run = await shell('sleep 10 & printf "%s\\n" "$!"; wait', { timeoutMs: 400 });
  assert.match(run.stopped ?? '', /wall time exceeded/);
  const pid = Number(run.stdout.trim());
  assert.ok(Number.isSafeInteger(pid) && pid > 0, run.stdout);
  await waitFor(() => !running(pid));
});

test('RSS guard samples the running group and reports the observed peak', options, async () => {
  const run = await shell('sleep 10 & wait', { rssMiB: 0.001 });
  assert.match(run.stopped ?? '', /sampled group RSS exceeded/);
  assert.ok((run.peakSampledRssMiB ?? 0) > 0.001);
});

const guardUrl = JSON.stringify(new URL('./guard.ts', import.meta.url).href);
const imported = `import { exclusive, guarded } from ${guardUrl};`;
const isolatedHome = () => mkdtempSync(join(tmpdir(), 'spock-guard-'));
const lockFile = (home: string) => join(home, '.cache', 'spock', 'feature-bench.lock');

function node(home: string, script: string) {
  return spawn(process.execPath, ['--input-type=module', '--eval', `${imported}\n${script}`], {
    env: { ...process.env, HOME: home }, stdio: ['ignore', 'pipe', 'pipe'],
  });
}

test('exclusive fails fast on existing locks and never steals a stale lock', options, async () => {
  const home = isolatedHome();
  try {
    const path = lockFile(home);
    mkdirSync(dirname(path), { recursive: true });
    writeFileSync(path, 'stale owner\n');
    const helper = node(home, `
      await exclusive(async () => { throw new Error('entered locked section'); });
    `);
    let stderr = '';
    helper.stderr.setEncoding('utf8').on('data', (data: string) => { stderr += data; });
    const [code] = await once(helper, 'close');
    assert.equal(code, 1);
    assert.match(stderr, /lock is busy/);
    assert.equal(readFileSync(path, 'utf8'), 'stale owner\n');
  } finally {
    rmSync(home, { recursive: true, force: true });
  }
});

test('exclusive releases after task rejection and can reacquire in the same process', options, async () => {
  const home = isolatedHome();
  try {
    const helper = node(home, `
      const result = await exclusive(async () => {
        await exclusive(async () => { throw new Error('nested task entered'); });
      }).catch((error) => error.message);
      if (!result.includes('lock is busy')) throw new Error(result);
      if (await exclusive(async () => 7) !== 7) throw new Error('wrong result');
    `);
    const [code] = await once(helper, 'close');
    assert.equal(code, 0);
    assert.ok(!existsSync(lockFile(home)));
  } finally {
    rmSync(home, { recursive: true, force: true });
  }
});

test('SIGTERM kills the active group and releases the per-user lock', options, async () => {
  const home = isolatedHome();
  const marker = join(home, 'descendant-pid');
  const helper = node(home, `
    await exclusive(() => guarded('/bin/sh', [
      '-c', 'sleep 10 & printf "%s\\\\n" "$!" > "$1"; wait', 'sh', ${JSON.stringify(marker)}
    ], process.cwd(), process.env, ${JSON.stringify(limits)}));
  `);
  const closed = once(helper, 'close');
  try {
    const descendant = () => existsSync(marker) ? Number(readFileSync(marker, 'utf8').trim()) : 0;
    await waitFor(() => descendant() > 0);
    assert.ok(existsSync(lockFile(home)));
    helper.kill('SIGTERM');
    const [code] = await closed;
    assert.equal(code, 143);
    assert.ok(!existsSync(lockFile(home)));
    await waitFor(() => !running(descendant()));
  } finally {
    helper.kill('SIGTERM');
    await closed;
    rmSync(home, { recursive: true, force: true });
  }
});
