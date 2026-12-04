#!/usr/bin/env node
// spock_wasm in real browsers (Chromium, WebKit, Firefox) through js/spock.js in a module Worker,
// as the playground runs it (RFD0011). Groups (--tests):
//   parity   each model of --corpus (not those that `use` a file): the Worker's report must equal
//            native `check --json`, timings and paths aside
//   deep     deep_nesting.py's 16 shapes at 100..12001 levels: a report or the nesting diagnostic,
//            never a bare RangeError or a trap (P1-Z); in WebKit, spock.js's explained
//            out-of-stack RangeError is allowed (P2-AZ, 585fa12)
//   rec      recursion to 100,001 calls (the engine's limit is 100,000)
//   p2ay     a comprehension of 200M elements, past wasm's memory (P2-AY)
//   cancel   worker.terminate() during a 100M-state run, then 20 rapid Run/Cancel cycles
//   memory   process memory before, during and after a cancelled 67M-state run
// After each hostile spec, die_hard must still give its first report. One JSON line per check
// in OUT/results.jsonl.
//
// usage: node wasm_browser.mjs --pkg crates/spock_wasm/pkg [--browsers chromium,webkit,firefox]
//          [--tests parity,deep,rec,p2ay,cancel,memory] [--native target/release/spock]
//          [--corpus specs] [--max 60] [--deep-dir DIR] [--cold 1] [--port 8765] [--out DIR]
// --cold 1 runs each deep spec in a fresh Worker; without it one Worker runs them in turn.
// Needs playwright-core (`npm i playwright-core`, then `npx playwright-core install webkit
// firefox chromium`): found from the working directory, or at PLAYWRIGHT_CORE.
import { spawn, spawnSync } from "node:child_process";
import { readFileSync, readdirSync, mkdirSync, appendFileSync, writeFileSync } from "node:fs";
import { join, dirname, resolve } from "node:path";
import { createRequire } from "node:module";
import { fileURLToPath, pathToFileURL } from "node:url";

const args = Object.fromEntries(process.argv.slice(2).reduce((acc, a, i, all) => {
  if (a.startsWith("--")) acc.push([a.slice(2), all[i + 1]]);
  return acc;
}, []));
const HERE = dirname(fileURLToPath(import.meta.url));
const RT = resolve(HERE, "..", "..");            // redteam/
const ROOT = resolve(RT, "..");                  // the repository
const pwPath = process.env.PLAYWRIGHT_CORE || createRequire(join(process.cwd(), "noop.js")).resolve("playwright-core");
const pw = await import(pathToFileURL(pwPath).href);
const { chromium, webkit, firefox } = pw.default ?? pw;
const browsers = (args.browsers || "chromium,webkit,firefox").split(",");
const pkg = resolve(args.pkg || join(ROOT, "crates/spock_wasm/pkg"));
const port = Number(args.port || 8765);
const base = `http://127.0.0.1:${port}/`;
const native = args.native || join(ROOT, "target/release/spock");
const tests = new Set((args.tests || "parity,deep,rec,p2ay,cancel,memory").split(","));
const corpus = args.corpus || join(ROOT, "specs");
const out = resolve(args.out || join(process.cwd(), "wasm_browser"));
const maxModels = Number(args.max || 60);
mkdirSync(out, { recursive: true });
const results = join(out, "results.jsonl");
const log = (row) => { appendFileSync(results, JSON.stringify(row) + "\n"); console.log(JSON.stringify(row).slice(0, 400)); };
const dieHard = readFileSync(join(ROOT, "specs/die_hard.spock"), "utf8");

// The hostile specs: deep_nesting.py's shapes, recursion, a long run, a wide run, P2-AY.
const specs = join(out, "specs");
mkdirSync(join(specs, "deep"), { recursive: true });
mkdirSync(join(specs, "hostile"), { recursive: true });
spawnSync("python3", ["-c", `
import sys
sys.path.insert(0, ${JSON.stringify(join(RT, "frontend"))})
import deep_nesting as dn
for s in ["or", "and", "plus", "elif", "paren", "not", "neg", "call", "tuple", "lets", "steplets", "ifstep", "elifstep", "anystep", "pattern", "ptype"]:
    for n in (100, 300, 500, 600, 1000, 3000, 12001):
        open(f"${join(specs, "deep")}/{s}_{n}.spock", "w").write(dn.HEAD + dn.body(s, n) + dn.TAIL)
`], { stdio: "inherit" });
for (const n of [1000, 10000, 50000, 99999, 100001]) {
  writeFileSync(join(specs, "hostile", `rec_${n}.spock`), `struct State { x: 0..=1 }
impl State {
    action init() -> State { State { x: 0 } }
    action step(self) -> State { require self.x < 1; Self { x: 1 } }
    fn f(self, n: Int) -> Int { if n <= 0 { 0 } else { 1 + self.f(n - 1) } }
    fn inv(self) -> Bool { self.x == 0 || self.f(${n}) == ${n} }
}
model m { init = State::init; next = State::step; invariants = [State::inv]; deadlock = false; }
`);
}
writeFileSync(join(specs, "hostile", "linear_100m.spock"), `struct State { a: 0..=100000000 }
impl State {
    action init() -> State { State { a: 0 } }
    action step(self) -> State { require self.a < 100000000; Self { a: self.a + 1 } }
}
model m { init = State::init; next = State::step; deadlock = false; }
`);
writeFileSync(join(specs, "hostile", "wide_26.spock"), `struct State { a: 0..=8191, b: 0..=8191 }
impl State {
    action init() -> State { State { a: 0, b: 0 } }
    action inc_a(self) -> State { require self.a < 8191; Self { ..self, a: self.a + 1 } }
    action inc_b(self) -> State { require self.b < 8191; Self { ..self, b: self.b + 1 } }
    action next(self) -> State { any { self.inc_a(), self.inc_b() } }
}
model m { init = State::init; next = State::next; deadlock = false; }
`);
writeFileSync(join(specs, "hostile", "p2ay_200m.spock"), `struct State { x: 0..=3, big: 0..=1073741823 }
impl State {
    action init() -> State { State { x: 0, big: 200000000 } }
    action step(self) -> State { require self.x < 3; Self { ..self, x: self.x + 1 } }
    fn setof(self) -> Bool { self.x < 2 || ({ y for y in self.x..=self.big }).len() > 0 }
}
model setof { init = State::init; next = State::step; invariants = [State::setof]; deadlock = false; }
`);
const server = spawn(process.execPath, [join(HERE, "server.mjs"), pkg, String(port)], { stdio: ["ignore", "pipe", "inherit"] });
await new Promise((ok) => server.stdout.once("data", ok));
process.on("exit", () => server.kill());

// A report as `check --json` prints it, minus what differs between runs and builds.
function strip(r) {
  if (!r || typeof r !== "object") return r;
  const c = JSON.parse(JSON.stringify(r));
  delete c.seconds; delete c.spec;
  const walk = (o) => {
    if (!o || typeof o !== "object") return;
    for (const k of Object.keys(o)) {
      if (k === "file" || k === "seconds" || k === "spec") delete o[k];
      else walk(o[k]);
    }
  };
  walk(c);
  return c;
}

function nativeCheck(file, model, maxDistinct) {
  const a = ["check", file, "--json", "--no-cache"];
  if (model) a.push("--model", model);
  if (maxDistinct) a.push("--max-distinct", String(maxDistinct));
  const p = spawnSync("timeout", ["60", native, ...a], { encoding: "utf8", maxBuffer: 1 << 28 });
  try { return JSON.parse(p.stdout); } catch { return { nativeError: (p.stderr || "").slice(0, 300), rc: p.status }; }
}

function modelsOf(src) {
  return [...src.matchAll(/^\s*model\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{/gm)].map((m) => m[1]);
}

// RSS of a process and its descendants, in MB (ps), for memory before and after Cancel.
function treeRss(pid) {
  if (!pid) return null;
  const seen = new Set([pid]);
  const queue = [pid];
  while (queue.length) {
    const p = queue.pop();
    const kids = spawnSync("pgrep", ["-P", String(p)], { encoding: "utf8" }).stdout.split("\n").filter(Boolean).map(Number);
    for (const k of kids) if (!seen.has(k)) { seen.add(k); queue.push(k); }
  }
  const ps = spawnSync("ps", ["-o", "rss=", "-p", [...seen].join(",")], { encoding: "utf8" }).stdout;
  return Math.round(ps.split("\n").filter(Boolean).reduce((s, x) => s + Number(x), 0) / 1024);
}

function classify(m) {
  if (m.timeout) return "timeout";
  if (m.terminated) return "terminated";
  if (m.ok) {
    const o = m.result?.outcome ?? {};
    if (o.kind === "error" && /nested deeper/.test(o.message || "")) return "limit";
    return "report:" + (o.kind ?? "?") + (o.kind === "error" ? ": " + String(o.message || "").slice(0, 100) : "");
  }
  const msg = m.error?.message || "";
  if (/nested deeper/.test(msg)) return "limit";
  // spock.js since 585fa12: out of the JavaScript engine's stack, explained (P2-AZ).
  if (m.error?.name === "RangeError" && /spock ran out of the JavaScript engine's stack/.test(msg)) return "stack";
  return `${m.error?.name}: ${msg.slice(0, 120)}`;
}

async function withBrowser(name, fn) {
  const engine = { chromium, webkit, firefox }[name];
  const browser = await engine.launch({ headless: true });
  try {
    const page = await browser.newPage();
    const errors = [];
    page.on("pageerror", (e) => errors.push(String(e)));
    page.on("crash", () => errors.push("PAGE CRASH"));
    await page.goto(base);
    await page.waitForFunction(() => window.harnessReady === true, null, { timeout: 30000 });
    const run = (source, options = {}, timeoutMs = 60000) =>
      page.evaluate(([s, o, t]) => window.harness.run(s, o, t), [source, options, timeoutMs]);
    const terminate = () => page.evaluate(() => window.harness.terminate());
    // launch() exposes no pid: the browser is the newest child of this node process.
    const kids = spawnSync("pgrep", ["-P", String(process.pid)], { encoding: "utf8" }).stdout.split("\n").filter(Boolean).map(Number);
    const pid = kids.length ? Math.max(...kids) : null;
    const first = await run(dieHard, {}, 60000);
    const firstKey = JSON.stringify(strip(first.result));
    // After a hostile spec, the same page must still give die_hard its first report.
    const healthy = async () => {
      const m = await run(dieHard, {}, 30000);
      return m.ok && JSON.stringify(strip(m.result)) === firstKey;
    };
    await fn({ name, page, run, terminate, healthy, pid, errors, browser });
    if (errors.length) log({ browser: name, test: "page", errors: errors.slice(0, 5) });
  } finally {
    await browser.close();
  }
}

for (const name of browsers) {
  await withBrowser(name, async (B) => {
    const iso = await B.page.evaluate(() => window.harness.isolated);
    log({ browser: name, test: "start", crossOriginIsolated: iso, pid: B.pid ?? null });

    if (tests.has("parity")) {
      let n = 0, same = 0, diff = 0, skip = 0;
      const files = readdirSync(corpus).filter((f) => f.endsWith(".spock")).sort();
      for (const f of files) {
        if (n >= maxModels) break;
        const src = readFileSync(join(corpus, f), "utf8");
        if (/^\s*use\s/m.test(src)) { skip++; continue; }
        for (const model of modelsOf(src)) {
          if (n >= maxModels) break;
          const nat = nativeCheck(join(corpus, f), model, 300000);
          if (nat.nativeError !== undefined || /max/i.test(JSON.stringify(nat.outcome ?? "")) && nat.outcome?.kind === "error") { skip++; continue; }
          const t0 = Date.now();
          const m = await B.run(src, { model, maxDistinct: 300000 }, 120000);
          n++;
          const ok = m.ok && JSON.stringify(strip(m.result)) === JSON.stringify(strip(nat));
          ok ? same++ : diff++;
          if (!ok) log({ browser: name, test: "parity", file: f, model, native: strip(nat), wasm: m.ok ? strip(m.result) : classify(m) });
          else log({ browser: name, test: "parity", file: f, model, same: true, wasm_ms: Math.round(m.ms ?? 0), wall_ms: Date.now() - t0, native_s: nat.seconds });
        }
      }
      log({ browser: name, test: "parity-summary", models: n, same, diff, skipped: skip });
    }

    if (tests.has("deep")) {
      const dir = args["deep-dir"] || join(specs, "deep");
      const bad = [];
      for (const f of readdirSync(dir).sort()) {
        // --cold 1: each spec in a fresh Worker, whose stack WebKit gives less room (071d47d).
        if (args.cold === "1") await B.terminate();
        const m = await B.run(readFileSync(join(dir, f), "utf8"), {}, 60000);
        const c = classify(m);
        const h = await B.healthy();
        // WebKit's Workers run out of stack under the front end's 512 levels (P2-AZ): there an
        // explained RangeError is the answer; in Chromium and Firefox it is a regression.
        const fine = c === "limit" || c.startsWith("report:") || (c === "stack" && name === "webkit");
        if (!fine || !h) bad.push(f);
        log({ browser: name, test: "deep", spec: f, got: c, ms: Math.round(m.ms ?? 0), healthy_after: h, cold: args.cold === "1" });
      }
      log({ browser: name, test: "deep-summary", specs: readdirSync(dir).length, bad });
    }

    if (tests.has("rec")) {
      const dir = join(specs, "hostile");
      for (const f of readdirSync(dir).filter((x) => x.startsWith("rec_")).sort()) {
        const m = await B.run(readFileSync(join(dir, f), "utf8"), {}, 120000);
        log({ browser: name, test: "rec", spec: f, got: classify(m), ms: Math.round(m.ms ?? 0), healthy_after: await B.healthy() });
      }
    }

    if (tests.has("p2ay")) {
      const src = readFileSync(join(specs, "hostile/p2ay_200m.spock"), "utf8");
      const rss0 = treeRss(B.pid);
      const m = await B.run(src, { model: "setof" }, 120000);
      log({ browser: name, test: "p2ay", got: classify(m), ms: Math.round(m.ms ?? 0), rss_before_mb: rss0, rss_after_mb: treeRss(B.pid), healthy_after: await B.healthy() });
    }

    if (tests.has("cancel")) {
      const big = readFileSync(join(specs, "hostile/linear_100m.spock"), "utf8");
      // One long run, cancelled after 3 s; then 20 quick Run/Cancel cycles.
      const p = B.run(big, {}, 600000);
      await new Promise((r) => setTimeout(r, 3000));
      const rssDuring = treeRss(B.pid);
      const t0 = Date.now();
      await B.terminate();
      const pm = await p;
      const h = await B.healthy();
      log({ browser: name, test: "cancel", first: classify(pm), rss_during_mb: rssDuring, ms_to_healthy: Date.now() - t0, healthy_after: h });
      let fails = 0;
      const t1 = Date.now();
      for (let i = 0; i < 20; i++) {
        const q = B.run(big, {}, 600000);
        await new Promise((r) => setTimeout(r, 50 + (i % 5) * 60));
        await B.terminate();
        const qm = await q;
        if (!qm.terminated) fails++;
      }
      const h2 = await B.healthy();
      log({ browser: name, test: "cancel-cycles", cycles: 20, not_terminated: fails, ms: Date.now() - t1, healthy_after: h2 });
    }

    if (tests.has("memory")) {
      const big = readFileSync(join(specs, "hostile/wide_26.spock"), "utf8");
      const rss0 = treeRss(B.pid);
      const mem0 = await B.page.evaluate(() => window.harness.memory()).catch(() => null);
      const p = B.run(big, {}, 600000);
      await new Promise((r) => setTimeout(r, 8000));
      const rss1 = treeRss(B.pid);
      await B.terminate();
      await p;
      await new Promise((r) => setTimeout(r, 3000));
      const rss2 = treeRss(B.pid);
      const mem2 = await B.page.evaluate(() => window.harness.memory()).catch(() => null);
      log({ browser: name, test: "memory", rss_before_mb: rss0, rss_running_mb: rss1, rss_after_cancel_mb: rss2,
        ua_memory_before: mem0, ua_memory_after: mem2, healthy_after: await B.healthy() });
    }
  });
}
console.log("WASM_BROWSER DONE");
server.kill();
process.exit(0);
