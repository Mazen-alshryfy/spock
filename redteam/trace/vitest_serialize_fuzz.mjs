#!/usr/bin/env node
// Fuzzes vitest-spock's trace serializers: a value either reaches the trace as the JSON that
// spock trace reads back as that same value, or the serializer throws. P0-O (NaN and undefined
// written as null or dropped, which spock trace reads as unknown) and P2-AC (Map, Set and class
// instances with private state written as `{}`, a struct with every field unknown) are this bug.
//
// Each seed builds a trace line with random state fields and arguments: faithful values (ints,
// bools, atoms as strings, null, -0, arrays, plain and null-prototype objects, boxed primitives,
// own enumerable getters) and unfaithful ones (NaN, ±Infinity, undefined, functions, symbols,
// BigInt, sparse arrays, Date, RegExp, Error, Map, Set, typed arrays, class instances, private
// fields, toJSON, symbol keys), nested in objects and arrays. A reference encoder gives the
// faithful JSON or throws. Each line goes through `createTrace().step(..).toNdjson()`, the
// Cloudflare `emitSpock`, and `createTraceSink(..).step` (with a fake SPOCK_TRACE binding that
// records the body it is sent), and the outcome is compared with the reference:
//
//   P2 SERIALIZE-WILDCARD      an unfaithful value passes and comes out as `{}` or a missing key,
//                              which spock trace reads as unknown where a struct or a state field
//                              is expected (inside a set, map or sequence it rejects `{}`)
//   P2 SERIALIZE-DIFFERS       a faithful line comes out different
//   P3 SERIALIZE-LOSSY         an unfaithful value passes and comes out as something else
//                              (a Date as a string), which spock trace rejects or misreads
//   P3 SERIALIZE-REJECTS-FAITHFUL  a faithful line throws (rejecting a class instance, faithful
//                              or not, is the safe direction and counts as ok)
//
//   node redteam/trace/vitest_serialize_fuzz.mjs --vitest-spock npm/vitest-spock [--seeds 0:500]
//
// --vitest-spock is the package directory (with dist/, after `npm run build`) or its dist/; under
// bun, a package directory without dist/ is fuzzed from its src/*.ts.
// Findings go to --out (default target/redteam/vitest_serialize_fuzz/) as findings.jsonl, one
// line per seed, serializer and kind; the tally is printed last. Exits 1 if anything was found.
import { existsSync, mkdirSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const here = dirname(fileURLToPath(import.meta.url));
const args = Object.fromEntries(process.argv.slice(2).reduce((acc, a, i, all) => {
  if (a.startsWith("--")) acc.push([a.slice(2), all[i + 1] && !all[i + 1].startsWith("--") ? all[i + 1] : "true"]);
  return acc;
}, []));
const repo = resolve(here, "..", "..");
// The built package (dist/*.js), or under bun its sources (src/*.ts) when there is no dist/.
let pkg = resolve(args["vitest-spock"] ?? join(repo, "npm", "vitest-spock"));
if (existsSync(join(pkg, "dist"))) pkg = join(pkg, "dist");
else if (existsSync(join(pkg, "src")) && typeof Bun !== "undefined") pkg = join(pkg, "src");
const ext = existsSync(join(pkg, "trace.js")) ? "js" : typeof Bun !== "undefined" && existsSync(join(pkg, "trace.ts")) ? "ts" : null;
if (ext === null) {
  console.error(`vitest_serialize_fuzz: no trace.js in ${pkg}: build vitest-spock (npm run build), run under bun on its sources, or pass --vitest-spock`);
  process.exit(2);
}
const [lo, hi] = (args.seeds ?? "0:500").split(":").map(Number);
const out = resolve(args.out ?? join(repo, "target", "redteam", "vitest_serialize_fuzz"));
mkdirSync(out, { recursive: true });

const { createTrace } = await import(pathToFileURL(join(pkg, `trace.${ext}`)));
const emitter = existsSync(join(pkg, "cloudflare", `emitter.${ext}`))
  ? await import(pathToFileURL(join(pkg, "cloudflare", `emitter.${ext}`))) : null;

// mulberry32
function rng(seed) {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

class Unfaithful extends Error {}

// What JSON.stringify writes and spock trace reads back as the same value, or a throw. `seen`
// notes class instances accepted on their own enumerable data: a serializer may reject those
// (the safe direction), so that isn't a finding.
const seen = { instance: false };
function faithful(v, path) {
  if (v === null || typeof v === "boolean" || typeof v === "string") return v;
  if (typeof v === "number") {
    if (!Number.isFinite(v)) throw new Unfaithful(`${path}: ${v}`);
    return v === 0 ? 0 : v;
  }
  if (typeof v !== "object") throw new Unfaithful(`${path}: ${typeof v}`);
  if (v instanceof Number || v instanceof String || v instanceof Boolean) {
    seen.instance = true;
    return v.valueOf();
  }
  if (Array.isArray(v)) {
    if (Object.getPrototypeOf(v) !== Array.prototype) throw new Unfaithful(`${path}: array subclass`);
    const xs = [];
    for (let i = 0; i < v.length; i += 1) {
      if (!(i in v)) throw new Unfaithful(`${path}[${i}]: hole`);
      xs.push(faithful(v[i], `${path}[${i}]`));
    }
    if (Object.keys(v).length !== v.length) throw new Unfaithful(`${path}: extra array keys`);
    return xs;
  }
  const proto = Object.getPrototypeOf(v);
  if (proto !== Object.prototype && proto !== null) {
    // A class instance is its own enumerable data, unless JSON.stringify can't see all of it:
    // built-ins (Map, Set, Date, RegExp, Error, typed arrays), getters on its prototype chain,
    // or no own data at all (private fields): those come out as `{}` or as something else.
    const name = proto?.constructor?.name ?? "exotic";
    const builtins = [Map, Set, WeakMap, WeakSet, Date, RegExp, Error, Promise, ArrayBuffer, DataView];
    if (builtins.some((c) => v instanceof c) || ArrayBuffer.isView(v)) throw new Unfaithful(`${path}: ${name} object`);
    if (Object.keys(v).length === 0) throw new Unfaithful(`${path}: ${name} object with no own data`);
    for (let q = proto; q && q !== Object.prototype; q = Object.getPrototypeOf(q)) {
      for (const d of Object.values(Object.getOwnPropertyDescriptors(q))) {
        if (d.get) throw new Unfaithful(`${path}: ${name} object with getters`);
      }
    }
    seen.instance = true;
  }
  if (typeof v.toJSON === "function") throw new Unfaithful(`${path}: toJSON`);
  // Symbol keys can't name a spec field, so JSON.stringify leaving them out loses nothing.
  const o = {};
  for (const k of Object.keys(v)) o[k] = faithful(v[k], `${path}.${k}`);
  return o;
}

function describe(v, depth = 0) {
  if (depth > 3) return "…";
  if (v === undefined) return "undefined";
  if (typeof v === "number") return Object.is(v, -0) ? "-0" : String(v);
  if (typeof v === "bigint") return `${v}n`;
  if (typeof v === "symbol") return String(v);
  if (typeof v === "function") return "function";
  if (typeof v !== "object" || v === null) return JSON.stringify(v);
  if (v instanceof Map) return `Map(${[...v].map(([k, x]) => `${describe(k, depth + 1)} => ${describe(x, depth + 1)}`).join(", ")})`;
  if (v instanceof Set) return `Set(${[...v].map((x) => describe(x, depth + 1)).join(", ")})`;
  if (v instanceof Date) return `Date(${v.getTime()})`;
  if (Array.isArray(v)) {
    const xs = [];
    for (let i = 0; i < v.length; i += 1) xs.push(i in v ? describe(v[i], depth + 1) : "<hole>");
    return `[${xs.join(", ")}]`;
  }
  const name = Object.getPrototypeOf(v)?.constructor?.name;
  const keys = Object.keys(v).map((k) => `${k}: ${describe(v[k], depth + 1)}`);
  const tag = name && name !== "Object" ? `${name} ` : Object.getPrototypeOf(v) === null ? "null-proto " : "";
  return `${tag}{${keys.join(", ")}${typeof v.toJSON === "function" ? ", toJSON()" : ""}}`;
}

class Account { #balance; constructor(b) { this.#balance = b; } get balance() { return this.#balance; } }
class Ballot { constructor(num, node) { this.num = num; this.node = node; } }
class Hidden { constructor(v) { this.v = v; } toJSON() { return undefined; } }

function gen(r, depth) {
  const pick = (xs) => xs[Math.floor(r() * xs.length)];
  const int = () => Math.floor(r() * 7) - 2;
  const leaf = [
    () => int(), () => int(), () => r() < 0.5, () => pick(["a", "b", "Working"]), () => null, () => -0,
    () => NaN, () => pick([Infinity, -Infinity]), () => undefined, () => () => 1, () => Symbol("s"),
    () => BigInt(int()), () => new Date(0), () => /x/, () => new Error("e"), () => new Number(int()),
    () => new Uint8Array([1, 2]), () => new Account(int()), () => new Ballot(int(), "a"),
    () => ({ toJSON() { return undefined; } }), () => ({ toJSON() { return NaN; } }), () => new Hidden(int()),
  ];
  const nodes = [
    () => { const n = 1 + Math.floor(r() * 3); const xs = []; for (let i = 0; i < n; i += 1) xs.push(gen(r, depth + 1)); return xs; },
    () => { const o = {}; for (const k of ["a", "b"].slice(0, 1 + Math.floor(r() * 2))) o[k] = gen(r, depth + 1); return o; },
    () => { const o = Object.create(null); o.a = gen(r, depth + 1); return o; },
    () => new Map([[int(), gen(r, depth + 1)]]),
    () => new Set([int()]),
    () => { const xs = [int(), int(), int()]; delete xs[1]; return xs; },
    () => { const o = { a: int() }; o[Symbol("k")] = 1; return o; },
    () => { const o = {}; Object.defineProperty(o, "a", { get: () => 3, enumerable: true }); return o; },
  ];
  // Mostly faithful leaves, so most lines pass and the unfaithful ones stand out.
  if (depth < 2 && r() < 0.3) return pick(nodes)();
  if (r() < 0.6) return pick(leaf.slice(0, 6))();
  return pick(leaf)();
}

function lineFor(seed) {
  const r = rng(seed);
  const state = {};
  const n = 1 + Math.floor(r() * 3);
  for (let i = 0; i < n; i += 1) state[`f${i}`] = gen(r, 0);
  const argv = r() < 0.5 ? [] : [gen(r, 1)];
  return { state, args: argv };
}

function sameJson(a, b) { return JSON.stringify(a) === JSON.stringify(b); }

// The value at `path` (".state.f0.a", "[1]") of x, or a marker when it is missing.
const MISSING = Symbol("missing");
function at(x, steps) {
  let cur = x;
  for (const s of steps) {
    if (cur === null || typeof cur !== "object" || !(s in cur)) return MISSING;
    cur = cur[s];
  }
  return cur;
}
function steps(path) {
  return [...`.${path}`.matchAll(/\.([^.[\]]+)|\[(\d+)\]/g)].map((m) => m[1] ?? Number(m[2]));
}

async function serializers(line) {
  const results = {};
  const pushed = [];
  const env = { SPOCK_TRACE: { fetch: async (_url, init) => { pushed.push(JSON.parse(init.body).line); return new Response("ok"); } } };
  const run = async (name, f) => {
    pushed.length = 0;
    try {
      const got = await f();
      results[name] = { ok: got };
    } catch (e) {
      results[name] = { threw: String(e).slice(0, 160) };
    }
  };
  await run("toNdjson", () => {
    const t = createTrace({ init: 0 });
    if (line.args.length) t.step("State::act", line.args, line.state); else t.step("State::act", line.state);
    return JSON.parse(t.toNdjson().split("\n")[1]);
  });
  if (emitter) {
    await run("emitSpock", async () => {
      await emitter.emitSpock(env, "s", { action: "State::act", ...(line.args.length ? { args: line.args } : {}), state: line.state });
      return pushed[0];
    });
    await run("createTraceSink", async () => {
      const sink = emitter.createTraceSink(env, "s");
      if (line.args.length) await sink.step("State::act", line.args, line.state); else await sink.step("State::act", line.state);
      return pushed[0];
    });
  }
  return results;
}

const tally = {};
const findings = [];
for (let seed = lo; seed < hi; seed += 1) {
  const line = lineFor(seed);
  let want;
  let why;
  seen.instance = false;
  try {
    want = { action: "State::act", ...(line.args.length ? { args: faithful(line.args, "args") } : {}), state: faithful(line.state, "state") };
  } catch (e) {
    if (!(e instanceof Unfaithful)) throw e;
    why = e.message;
  }
  const results = await serializers(line);
  for (const [name, res] of Object.entries(results)) {
    let kind = null;
    if (want !== undefined && res.threw && seen.instance) kind = null;
    else if (want !== undefined && res.threw) kind = "P3 SERIALIZE-REJECTS-FAITHFUL";
    else if (want !== undefined && !sameJson(res.ok, want)) kind = "P2 SERIALIZE-DIFFERS";
    else if (want === undefined && res.ok !== undefined) {
      const path = why.split(":")[0];
      const got = at(res.ok, steps(path));
      const empty = got === MISSING || (got !== null && typeof got === "object" && !Array.isArray(got) && Object.keys(got).length === 0);
      kind = empty ? "P2 SERIALIZE-WILDCARD" : "P3 SERIALIZE-LOSSY";
    }
    const tag = kind ?? (want === undefined || res.threw ? "ok (rejected)" : "ok");
    tally[tag] = (tally[tag] ?? 0) + 1;
    if (kind) {
      const f = { seed, serializer: name, kind, unfaithful: why ?? null, line: describe(line), got: res.ok ?? res.threw };
      findings.push(f);
      if (findings.length <= 40) console.log(`${kind}: seed ${seed} ${name}: ${why ?? ""} ${describe(line).slice(0, 160)} -> ${JSON.stringify(res.ok ?? res.threw).slice(0, 120)}`);
    }
  }
}
writeFileSync(join(out, "findings.jsonl"), findings.map((f) => JSON.stringify(f)).join("\n") + (findings.length ? "\n" : ""));
console.log(JSON.stringify(tally));
process.exit(findings.length ? 1 : 0);
