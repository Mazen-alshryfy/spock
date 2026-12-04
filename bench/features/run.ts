// End-to-end, paired CLI timings; see bench/README.md. Requires Node >= 22.18 on POSIX.
import { execFileSync } from 'node:child_process';
import { mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from 'node:fs';
import { arch, cpus, loadavg, platform, release, tmpdir, totalmem } from 'node:os';
import { join, resolve } from 'node:path';
import { parseArgs } from 'node:util';
import type { Target } from './case.ts';
import { fleetCases } from './fleet.ts';
import { exclusive, guarded } from './guard.ts';
import { smvCases } from './smv.ts';
import { mdpCases } from './mdp.ts';
import { quintCases } from './quint.ts';
import { APALACHE, command, LIMITS, materialize, sha256, STATE_CAP, toolchain } from './targets.ts';
import { verdict, type Answer } from './verdict.ts';

const git = (...args: string[]) => execFileSync('git', args, { encoding: 'utf8' }).trim();

interface Sample {
  target: Target; round: number; wallMs: number; load1: number; peakSampledRssMiB: number | null;
  exit: number | null; answer?: Answer; error?: string;
}
export interface Point {
  id: string; feature: string; size: number; expected: boolean; port: string;
  inputsSha256: string; samples: Sample[];
}
const cases = [...smvCases(), ...fleetCases(), ...mdpCases(), ...quintCases()];
function config() {
  const { values } = parseArgs({ options: {
    ports: { type: 'string', default: 'nusmv,prism,quint' }, cases: { type: 'string' },
    repeats: { type: 'string', default: '3' }, out: { type: 'string' },
  } });
  if (!values.out) throw Error('--out /path/to/new-run.json is required');
  const ports = values.ports!.split(',');
  if (ports.some(t => !cases.some(c => c.other.tool === t))) throw Error('unknown port in --ports');
  const ids = values.cases?.split(',');
  const selected = cases.filter(c => ports.includes(c.other.tool) && (!ids || ids.includes(c.id)));
  if (!selected.length || ids?.some(id => !selected.some(c => c.id === id))) throw Error('empty or unknown case');
  const repeats = Number(values.repeats);
  if (!Number.isInteger(repeats) || repeats < 1 || repeats > 9) throw Error('--repeats must be 1..9');
  if (!process.env.SPOCK_REV) throw Error('set SPOCK_REV to the commit of the SAVED release-build binary');
  return { selected, repeats, ports: [...new Set(selected.map(c => c.other.tool))], out: resolve(values.out),
    spockRev: git('rev-parse', '--verify', process.env.SPOCK_REV + '^{commit}') };
}

async function run() {
  const { selected, repeats, ports, out, spockRev } = config(), tools = toolchain(ports);
  const versions: Record<string, string> = { node: process.version,
    spock: execFileSync(tools.spock, ['--version'], { encoding: 'utf8', timeout: 5000 }).trim() };
  if (tools.quint) {
    versions.quint = execFileSync(tools.quint, ['--version'], { encoding: 'utf8', timeout: 5000 }).trim();
    versions.apalache = APALACHE;
  }
  if (tools.javaHome) {
    versions.java = readFileSync(join(tools.javaHome, 'release'), 'utf8')
      .split('\n').filter(s => /^(JAVA_RUNTIME_VERSION|IMPLEMENTOR)=/.test(s)).join(' ');
  }
  const data = {
    schemaVersion: 1, generatedAt: new Date().toISOString(), completed: false,
    harnessCommit: git('rev-parse', 'HEAD'), dirty: Boolean(git('status', '--porcelain')),
    spockRev, versions, binaries: tools.binaries,
    machine: { os: platform(), release: release(), arch: arch(), cpu: cpus()[0]?.model, cpus: cpus().length, ramBytes: totalmem() },
    config: { ports, repeats, warmups: 1, workers: 1, stateCap: STATE_CAP, limits: LIMITS,
      jvmActiveProcessors: 1, heapMiBPerJvm: 512, nice: 10, rssSampleMs: 200, serial: true },
    points: [] as Point[],
  };
  // Never destroy an earlier run; atomically replace only our own partial result.
  writeFileSync(out, JSON.stringify(data), { flag: 'wx' });
  const save = () => { writeFileSync(out + '.tmp', JSON.stringify(data, null, 2) + '\n'); renameSync(out + '.tmp', out); };
  const root = mkdtempSync(join(tmpdir(), 'spock-feature-bench-'));
  try {
    for (const c of selected) {
      const cwd = materialize(c, root);
      const point: Point = { id: c.id, feature: c.feature, size: c.size, expected: c.expected, port: c.other.tool,
        inputsSha256: sha256(JSON.stringify(c)), samples: [] };
      data.points.push(point);
      const targets: Target[] = ['jit', 'vm', c.other.tool];
      for (let round = 0; round <= repeats; round++) {
        // Paired rounds, rotating first engine so startup and load don't always favour one.
        for (let i = 0; i < targets.length; i++) {
          const t = targets[(i + round) % targets.length]!;
          const cmd = await command(c, t, cwd, tools);
          const load1 = loadavg()[0]!;
          const raw = await guarded(cmd.bin, cmd.args, cmd.cwd, cmd.env, LIMITS);
          const sample: Sample = { target: t, round, wallMs: raw.wallMs, load1,
            peakSampledRssMiB: raw.peakSampledRssMiB, exit: raw.code };
          point.samples.push(sample);
          try {
            if (raw.stopped !== null) throw Error(raw.stopped);
            // Spock's stdout is a single JSON value. Do not mistake stderr for a verdict.
            sample.answer = verdict(c, t, raw.code, raw.stdout);
            if (t === 'nusmv') versions.nusmv = versionFrom(raw.stdout, /This is NuSMV ([^\s]+)/);
            if (t === 'prism') versions.prism = versionFrom(raw.stdout, /^Version:\s*([^\s]+)/m);
            if (t === 'quint' && !raw.stdout.includes('Starting checker server on port')) throw Error('no fresh Apalache server');
          } catch (e) {
            sample.error = String(e);
            save();
            console.error(raw.stdout.slice(0, 3000), raw.stderr.slice(-3000));
            throw Error(`${c.id}/${t} round ${round}: ${sample.error}`);
          }
        }
        save();
      }
      console.log(`${c.id}: ${targets.join('/')} agree (${point.expected}); ${repeats} timed rounds`);
    }
    data.completed = true; save(); console.log(out);
  } finally { rmSync(root, { recursive: true, force: true }); }
}

function versionFrom(text: string, re: RegExp): string {
  const version = re.exec(text)?.[1];
  if (!version) throw Error('missing tool version');
  return version;
}

await exclusive(run);
