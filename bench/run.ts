// Benchmarks spock against TLC on the ports in specs/pairs.json (RFD0004).
//
// The question: how long do `spock check` and TLC take, on 1 worker and on every core, to
// check the same models, and do they agree? The baseline is TLC, run as the oracle runs it,
// and, with --baseline, spock built from an earlier commit, run as spock is.
// Each point is one engine on one model with one number of workers: a warm-up run, then
// --repeats measured runs of the whole command, wall clock. Spock and its baseline take turns,
// run by run. Results are saved after every point to bench/results/<run>.json, with
// provenance; plot.ts draws them.
//
//   node bench/run.ts --examples ~/Developer/github.com/tlaplus/Examples/main \
//     --tlc ~/.cache/spock/tlc-deps/tools/tla2tools.jar --class-path DIR... \
//     [--models lamport_mutex,bakery] [--workers 1,4,8,12] [--repeats 3] [--engines spock,tlc]
//     [--baseline BIN --baseline-commit SHA] [--tlc-repeats N] [--tlc-warmup yes|no]
//     [--name RUN] [--deadline SECONDS]

import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdtempSync, readFileSync, rmSync, writeFileSync, renameSync } from "node:fs";
import { cpus, loadavg, totalmem, tmpdir, platform, release, arch } from "node:os";
import { join, resolve } from "node:path";

const SCHEMA_VERSION = 1;

/** `baseline` is spock built from an earlier commit. */
type Engine = "spock" | "baseline" | "tlc";

interface Pair {
  spock: string;
  model: string;
  tla: string;
  cfg: string;
  /** False when the port leaves out the config's symmetry, which the engine doesn't apply
   * yet: TLC then checks the config without its SYMMETRY line, as spock_oracle does. */
  symmetry?: boolean;
}

/** What a check found, as either engine reports it. */
interface Answer {
  kind: string;
  name: string | null;
  distinct: number | null;
  generated: number | null;
  depth: number | null;
}

interface Run {
  wallSeconds: number;
  /** The engine's own timing, when it reports one (spock's `seconds`). */
  engineSeconds: number | null;
  exitCode: number | null;
  answer: Answer;
  /** The load averages (1, 5, 15 minutes) when the run started. */
  load: number[];
}

interface Point {
  model: string;
  spock: string;
  tla: string;
  cfg: string;
  /** Whether TLC applied the config's symmetry. */
  symmetry: boolean;
  engine: Engine;
  workers: number;
  warmup: Run | null;
  runs: Run[];
}

interface Config {
  examples: string;
  spockBin: string;
  /** Spock built from `baseline.commit`, when the run has a baseline. */
  baseline: { bin: string; commit: string } | null;
  java: string;
  tlc: string;
  classPath: string[];
  models: string[];
  workers: number[];
  repeats: number;
  /** TLC's measured runs per point, and whether it gets a warm-up: one long TLC run varies
   * little, and the large models take minutes each. */
  tlcRepeats: number;
  tlcWarmup: boolean;
  engines: Engine[];
  deadlineSeconds: number;
  name: string;
}

function parseArgs(argv: string[]): Config {
  const value = (flag: string): string | undefined => {
    const i = argv.indexOf(flag);
    return i >= 0 ? argv[i + 1] : undefined;
  };
  const all = (flag: string): string[] =>
    argv.flatMap((a, i) => (a === flag && argv[i + 1] ? [argv[i + 1]] : []));
  const list = (flag: string, fallback: string): string[] => (value(flag) ?? fallback).split(",");
  const examples = value("--examples");
  const tlc = value("--tlc");
  if (!examples || !tlc) {
    console.error("usage: node bench/run.ts --examples DIR --tlc tla2tools.jar [options]");
    process.exit(2);
  }
  const baselineBin = value("--baseline");
  const baselineCommit = value("--baseline-commit");
  if (!baselineBin !== !baselineCommit) {
    throw new Error("--baseline needs --baseline-commit, the commit the binary was built from");
  }
  const fallback = baselineBin ? "spock,baseline,tlc" : "spock,tlc";
  const engines = list("--engines", fallback).map((e) => {
    if (e !== "spock" && e !== "baseline" && e !== "tlc") throw new Error(`unknown engine ${e}`);
    if (e === "baseline" && !baselineBin) throw new Error("the baseline engine needs --baseline");
    return e as Engine;
  });
  const commit = git(["rev-parse", "--short", "HEAD"]);
  return {
    examples: resolve(examples),
    spockBin: resolve(value("--spock") ?? "target/release/spock"),
    baseline:
      baselineBin && baselineCommit
        ? { bin: resolve(baselineBin), commit: git(["rev-parse", baselineCommit]) }
        : null,
    java: value("--java") ?? "/opt/homebrew/opt/openjdk/bin/java",
    tlc: resolve(tlc),
    classPath: all("--class-path").map((p) => resolve(p)),
    models: list("--models", "lamport_mutex,bakery,game_of_life,paxos_commit"),
    workers: list("--workers", "1,4,8,12").map(Number),
    repeats: Number(value("--repeats") ?? "3"),
    tlcRepeats: Number(value("--tlc-repeats") ?? value("--repeats") ?? "3"),
    tlcWarmup: (value("--tlc-warmup") ?? "yes") === "yes",
    engines,
    deadlineSeconds: Number(value("--deadline") ?? "900"),
    name: value("--name") ?? `${new Date().toISOString().slice(0, 10)}-${commit}`,
  };
}

function git(args: string[]): string {
  return spawnSync("git", args, { encoding: "utf8" }).stdout.trim();
}

const noAnswer = (kind: string): Answer => ({
  kind,
  name: null,
  distinct: null,
  generated: null,
  depth: null,
});

/** Each binary's flag to check without its cache (RFD0002), so every run explores; builds
 * from before the cache have none. `check`'s own help lists it: the top-level help of the
 * current command line lists only the subcommands. */
const noCacheFlags = new Map<string, string[]>();
function noCache(bin: string): string[] {
  let flags = noCacheFlags.get(bin);
  if (!flags) {
    const usage = spawnSync(bin, ["check", "--help"], { encoding: "utf8" }).stdout ?? "";
    flags = usage.includes("--no-cache") ? ["--no-cache"] : [];
    noCacheFlags.set(bin, flags);
  }
  return flags;
}

function runSpock(config: Config, bin: string, pair: Pair, workers: number): Run {
  const flags = noCache(bin);
  const load = loadavg();
  const started = performance.now();
  const out = spawnSync(
    bin,
    ["check", pair.spock, "--model", pair.model, "--workers", String(workers), "--json", ...flags],
    { encoding: "utf8", timeout: config.deadlineSeconds * 1000, maxBuffer: 1 << 28 },
  );
  const wallSeconds = (performance.now() - started) / 1000;
  if (out.error) {
    return { wallSeconds, engineSeconds: null, exitCode: null, answer: noAnswer("timeout"), load };
  }
  try {
    const report = JSON.parse(out.stdout);
    const answer: Answer = {
      kind: report.outcome.kind,
      name: report.outcome.name ?? null,
      distinct: report.distinct,
      generated: report.generated,
      depth: report.depth,
    };
    return { wallSeconds, engineSeconds: report.seconds, exitCode: out.status, answer, load };
  } catch {
    return { wallSeconds, engineSeconds: null, exitCode: out.status, answer: noAnswer("unparsed"), load };
  }
}

/** TLC's answer, from what it printed. */
function parseTlc(stdout: string): Answer {
  const last = (re: RegExp): RegExpMatchArray | null => {
    const all = [...stdout.matchAll(new RegExp(re.source, "g"))];
    return all.length ? all[all.length - 1] : null;
  };
  const num = (s: string | undefined): number | null => (s ? Number(s.replace(/,/g, "")) : null);
  const counts = last(/([\d,]+) states generated, ([\d,]+) distinct states found/);
  const depth = last(/The depth of the complete state graph search is (\d+)/);
  let kind = "error";
  let name: string | null = null;
  let m: RegExpMatchArray | null;
  if (stdout.includes("Model checking completed. No error has been found.")) kind = "ok";
  else if ((m = stdout.match(/Error: Invariant (\S+) is violated/))) [kind, name] = ["invariant", m[1]];
  else if ((m = stdout.match(/Error: Action property (\S+) is violated/))) [kind, name] = ["step property", m[1]];
  else if (stdout.includes("Error: Deadlock reached")) kind = "deadlock";
  else if (stdout.includes("Temporal properties were violated")) kind = "temporal";
  return { kind, name, distinct: num(counts?.[2]), generated: num(counts?.[1]), depth: num(depth?.[1]) };
}

/** A TLC config without its comments, which may nest, and without SYMMETRY and its operand,
 * as spock_oracle's without_symmetry (crates/spock_oracle/src/tlc.rs). */
function withoutSymmetry(cfg: string): string {
  let text = "";
  let depth = 0;
  for (let i = 0; i < cfg.length; i++) {
    const [c, next] = [cfg[i], cfg[i + 1]];
    if (c === "(" && next === "*") [depth, i] = [depth + 1, i + 1];
    else if (c === "*" && next === ")" && depth > 0) [depth, i] = [depth - 1, i + 1];
    else if (c === "\\" && next === "*" && depth === 0) while (i + 1 < cfg.length && cfg[i + 1] !== "\n") i++;
    else if (depth === 0) text += c;
  }
  return text.replace(/(?<![A-Za-z0-9_])SYMMETRY(?![A-Za-z0-9_])\s*[A-Za-z0-9_]*/g, "");
}

let tlcVersion: string | null = null;

function runTlc(config: Config, pair: Pair, workers: number): Run {
  const scratch = mkdtempSync(join(tmpdir(), "spock-bench-"));
  let cfg = join(config.examples, pair.cfg);
  if (pair.symmetry === false) {
    const stripped = join(scratch, "without-symmetry.cfg");
    writeFileSync(stripped, withoutSymmetry(readFileSync(cfg, "utf8")));
    cfg = stripped;
  }
  const load = loadavg();
  const started = performance.now();
  const out = spawnSync(
    config.java,
    [
      "-XX:+UseParallelGC",
      "-cp",
      [config.tlc, ...config.classPath].join(":"),
      "tlc2.TLC",
      "-workers",
      String(workers),
      "-lncheck",
      "final",
      "-cleanup",
      "-noGenerateSpecTE",
      "-metadir",
      join(scratch, "meta"),
      "-config",
      cfg,
      join(config.examples, pair.tla),
    ],
    { cwd: scratch, encoding: "utf8", timeout: config.deadlineSeconds * 1000, maxBuffer: 1 << 28 },
  );
  const wallSeconds = (performance.now() - started) / 1000;
  rmSync(scratch, { recursive: true, force: true });
  if (out.error) {
    return { wallSeconds, engineSeconds: null, exitCode: null, answer: noAnswer("timeout"), load };
  }
  tlcVersion ??= out.stdout.match(/TLC2 Version (.*)/)?.[1]?.trim() ?? null;
  return { wallSeconds, engineSeconds: null, exitCode: out.status, answer: parseTlc(out.stdout), load };
}

function median(xs: number[]): number {
  const s = [...xs].sort((a, b) => a - b);
  return s.length % 2 ? s[(s.length - 1) / 2] : (s[s.length / 2 - 1] + s[s.length / 2]) / 2;
}

function sha256(path: string): string {
  return createHash("sha256").update(readFileSync(path)).digest("hex");
}

function save(path: string, data: unknown) {
  // Written whole, then moved in place, so an interrupted run leaves the last good file.
  writeFileSync(`${path}.tmp`, JSON.stringify(data, null, 2) + "\n");
  renameSync(`${path}.tmp`, path);
}

const config = parseArgs(process.argv.slice(2));
const pairs: Pair[] = JSON.parse(readFileSync("specs/pairs.json", "utf8"));
const selected = config.models.map((name) => {
  const pair = pairs.find((p) => p.spock === `specs/${name}.spock`);
  if (!pair) throw new Error(`no pair for specs/${name}.spock in specs/pairs.json`);
  return pair;
});
const java = spawnSync(config.java, ["-version"], { encoding: "utf8" }).stderr.split("\n")[0];
// Provenance, taken once before the first run: the tree the binary was built from, and the
// binary itself.
const dirtyPaths = git(["diff", "--name-only", "HEAD"])
  .split("\n")
  .filter((path) => path !== "");
const source = {
  commit: git(["rev-parse", "HEAD"]),
  dirty: dirtyPaths.length > 0,
  dirtyPaths,
  spockSha256: sha256(config.spockBin),
  baseline: config.baseline && { commit: config.baseline.commit, spockSha256: sha256(config.baseline.bin) },
};
const path = resolve("bench/results", `${config.name}.json`);
const points: Point[] = [];
const results = () => ({
  schemaVersion: SCHEMA_VERSION,
  generatedAt: new Date().toISOString(),
  ...source,
  machine: {
    cpu: cpus()[0]?.model ?? "unknown",
    cores: cpus().length,
    memoryBytes: totalmem(),
    os: `${platform()} ${release()} ${arch()}`,
  },
  tools: { tlc: tlcVersion, java, node: process.version },
  config,
  notes: [
    "Each run is the whole command, timed with the wall clock around it: for spock, parsing, " +
      "type checking, compiling and checking; for TLC, the JVM's start as well.",
    "Each point starts with one unmeasured warm-up run, unless tlcWarmup is false for TLC.",
    "TLC runs as spock_oracle runs it, with -workers set per point, and without the " +
      "config's SYMMETRY for a pair whose port leaves symmetry out.",
    "With several workers, TLC's depth is an estimate and its counts can differ; parity is " +
      "judged on its 1-worker answer.",
    "The machine is shared: each run records the load averages at its start.",
    "The baseline engine is spock built from baseline.commit, run as spock is; the two take " +
      "turns, run by run, after one warm-up run each.",
  ],
  points,
});

function record(pair: Pair, engine: Engine, workers: number, warmup: Run | null, runs: Run[]) {
  points.push({
    model: pair.model,
    spock: pair.spock,
    tla: pair.tla,
    cfg: pair.cfg,
    symmetry: pair.symmetry !== false,
    engine,
    workers,
    warmup,
    runs,
  });
  save(path, results());
  const a = (runs[0] ?? warmup)?.answer;
  const wall = median(runs.map((r) => r.wallSeconds));
  console.log(
    `${pair.spock} ${engine} w=${workers}: median ${wall.toFixed(3)} s over ${runs.length}` +
      ` (${a?.kind}, ${a?.distinct} distinct, depth ${a?.depth}, load ${runs[0]?.load[0].toFixed(1)})`,
  );
}

const spocks = config.engines.filter((e) => e !== "tlc");
const bin = (engine: Engine) =>
  engine === "baseline" ? (config.baseline?.bin ?? "") : config.spockBin;
for (const pair of selected) {
  for (const workers of config.workers) {
    // Spock and its baseline take turns, so a change in the machine's load touches both.
    const warmups = spocks.map((e) => runSpock(config, bin(e), pair, workers));
    const runs: Run[][] = spocks.map(() => []);
    for (let i = 0; i < config.repeats; i++) {
      spocks.forEach((e, j) => runs[j].push(runSpock(config, bin(e), pair, workers)));
    }
    spocks.forEach((e, j) => record(pair, e, workers, warmups[j], runs[j]));
  }
  if (config.engines.includes("tlc")) {
    for (const workers of config.workers) {
      const warmup = config.tlcWarmup ? runTlc(config, pair, workers) : null;
      const runs: Run[] = [];
      for (let i = 0; i < config.tlcRepeats; i++) runs.push(runTlc(config, pair, workers));
      record(pair, "tlc", workers, warmup, runs);
    }
  }
}
console.log(`wrote ${path}`);
