#!/usr/bin/env node
// P1-Z after 66b78bb: calls made with V8's stack nearly used up, many times over, through
// js/spock.js (which replaces the instance after any exception but a SpockError) or, with
// --raw, through wasm-bindgen's bindings alone (which refuse the call after one that stopped
// in the module, then get a new instance). After each sweep every SPEC:MODEL must give the
// report it gave first, and so must the sweep's own call.
//
// A sweep is the owner's withLittleStack (crates/spock_wasm/js/spock.test.mjs): recurse as
// deep as JavaScript goes, then try the call at each frame on the way back up until one
// returns. The calls before it throw RangeError, in the bindings' JavaScript, in the module's
// frames, or in the allocator the bindings call outside the module's guard
// (__wbindgen_malloc/free), each at a different point of the call. This counts how each
// attempt ended: range (RangeError), refused (the module's refusal), trap
// (WebAssembly.RuntimeError), other.
//
// Build PKG as crates/spock_wasm/build.sh does (wasm-bindgen --target web
// --experimental-reset-state-function, plus js/spock.js and {"type": "module"}).
//
// usage: little_stack.mjs PKG [--raw] [--rounds N] [--depths 100,300,500] SPEC:MODEL...
//        (exit 1 if a report changes, a call traps, or one ends in an unexpected exception)
import { readFileSync } from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";

const args = process.argv.slice(2);
let raw = false, rounds = 20, depths = [100, 300, 500];
const rest = [];
for (let i = 0; i < args.length; i++) {
  if (args[i] === "--raw") raw = true;
  else if (args[i] === "--rounds") rounds = parseInt(args[++i], 10);
  else if (args[i] === "--depths") depths = args[++i].split(",").map(Number);
  else rest.push(args[i]);
}
const [pkgArg, ...cases] = rest;
if (!pkgArg || cases.length === 0) {
  console.error("usage: little_stack.mjs PKG [--raw] [--rounds N] [--depths 100,300,500] SPEC:MODEL...");
  process.exit(2);
}
const pkg = path.resolve(pkgArg);
const wrapper = await import(pathToFileURL(path.join(pkg, "spock.js")).href);
const bindings = await import(pathToFileURL(path.join(pkg, "spock_wasm.js")).href);
wrapper.initSync({ module: readFileSync(path.join(pkg, "spock_wasm_bg.wasm")) });

function chain(n) {
  const inv = Array.from({ length: n }, (_, i) => `self.x == ${i % 2}`).join(" || ");
  return `struct State { x: 0..=1, k: 0..=1 }
impl State {
    action init() -> State { State { x: 0, k: 0 } }
    action b(self) -> State { require self.k < 1; Self { ..self, k: 1 } }
    fn inv(self) -> Bool { ${inv} }
}
model m { init = State::init; next = State::b; invariants = [State::inv]; deadlock = false; }
`;
}

function strip(d) {
  delete d.seconds;
  return JSON.stringify(d);
}
const check = raw
  ? (src, opts) => strip(JSON.parse(bindings.check(src, JSON.stringify(opts))))
  : (src, opts) => strip(wrapper.check(src, opts));

let firstTrap = null;
function kind(e) {
  if (e instanceof RangeError) return "range";
  if (/stopped without returning/.test(String(e?.message))) return "refused";
  if (e instanceof WebAssembly.RuntimeError) {
    if (!firstTrap) firstTrap = String(e.message).slice(0, 120);
    return "trap";
  }
  return `other(${e?.name}: ${String(e?.message).slice(0, 60)})`;
}

/** One sweep of `call`; how each attempt ended, and what the one that returned gave. */
function sweep(call) {
  const ends = {};
  const down = () => {
    try {
      const below = down();
      if (below !== undefined) return below;
    } catch (e) {
      if (!(e instanceof RangeError)) throw e;
    }
    try {
      return { value: call() };
    } catch (e) {
      const k = kind(e);
      ends[k] = (ends[k] || 0) + 1;
      return k === "range" || k === "refused" ? undefined : { value: `THREW ${k}` };
    }
  };
  return { ...down(), ends };
}

/** A good spec's report, or how its call ended; one refused call is allowed in --raw. */
function settle(src, opts) {
  for (let i = 0; i < 2; i++) {
    try {
      return check(src, opts);
    } catch (e) {
      const k = kind(e);
      if (!(raw && k === "refused" && i === 0)) return `THREW ${k}`;
    }
  }
}

const good = cases.map((c) => {
  const [file, model] = c.split(":");
  const src = readFileSync(file, "utf8");
  const opts = model ? { model } : {};
  return { name: c, src, opts, before: check(src, opts) };
});
const deep = depths.map((n) => ({ n, src: chain(n), before: check(chain(n), {}) }));
let bad = 0;
const total = {};
for (let round = 1; round <= rounds; round++) {
  for (const d of deep) {
    const s = sweep(() => check(d.src, {}));
    for (const [k, v] of Object.entries(s.ends)) total[k] = (total[k] || 0) + v;
    const changed = [];
    if (s.value !== d.before) changed.push(`chain(${d.n}) in the sweep: ${String(s.value).slice(0, 80)}`);
    if (Object.keys(s.ends).some((k) => k === "trap" || k.startsWith("other"))) changed.push(`ends ${JSON.stringify(s.ends)}`);
    for (const g of good) {
      const after = settle(g.src, g.opts);
      if (after !== g.before) changed.push(`${g.name}: ${String(after).slice(0, 80)}`);
    }
    const again = settle(d.src, {});
    if (again !== d.before) changed.push(`chain(${d.n}) after: ${String(again).slice(0, 80)}`);
    if (changed.length) {
      bad += changed.length;
      console.log(`round ${round} chain(${d.n}) ends ${JSON.stringify(s.ends)}`);
      for (const c of changed) console.log(`  DIFF ${c}`);
    }
  }
}
if (firstTrap) console.log(`first trap: ${firstTrap}`);
console.log(`LITTLE_STACK ${raw ? "raw bindings" : "spock.js"}: ${rounds} rounds x ${depths.length} depths, attempts ended ${JSON.stringify(total)}, ${bad} changed`);
process.exit(bad ? 1 : 0);
