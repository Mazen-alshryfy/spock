#!/usr/bin/env node
// P1-Z: does spock_wasm's instance survive a spec nested deep enough to overflow the stack?
//
// A deep `||` chain makes check() throw RangeError ("Maximum call stack size exceeded": V8's
// own stack, about 1 MB in node, binds before the module's 8 MiB shadow stack). V8 unwinds the
// wasm frames without their epilogues, so the shadow stack pointer is not restored. Two such
// errors leave the instance working; at the third deep call it throws "RuntimeError: memory
// access out of bounds", and so does every later check() on it, of any spec (at 3f3ee09, node
// 26: `||` chains pass up to 1,200 terms on a fresh instance and overflow at 1,400).
//
// Build node bindings first:
//   cargo gc build -p spock_wasm --target wasm32-unknown-unknown --profile wasm-release
//   wasm-bindgen --target nodejs --out-dir PKG target/wasm32-unknown-unknown/wasm-release/spock_wasm.wasm
// Since f5d9673 the front end stops expressions at 512 levels in wasm ("expression is nested deeper
// than 512 levels", an error report), so the built-in `||` chain no longer overflows; a chain of
// `let`s, which the limit doesn't count, still does (RangeError at about 5,000 lets in node 26).
// --deep FILE makes FILE the deep spec (redteam/frontend/deep_nesting.py --out DIR writes them).
// Each RangeError leaks a little of the shadow stack, so a shallower overflow takes more rounds
// (--rounds, default 3): at 77e3b1f a fn of 5,000 lets poisons the instance at the 21st.
//
// usage: reuse_after_overflow.js [--deep FILE] [--rounds N] PKG SPEC:MODEL...
//        (exit 1 if a good spec's report changes)
const fs = require("fs");
const path = require("path");
const args = process.argv.slice(2);
let deepFile = null, rounds = 3;
for (;;) {
  if (args[0] === "--deep") { deepFile = args[1]; args.splice(0, 2); }
  else if (args[0] === "--rounds") { rounds = parseInt(args[1], 10); args.splice(0, 2); }
  else break;
}
const [pkg, ...cases] = args;
if (!pkg || cases.length === 0) {
  console.error("usage: reuse_after_overflow.js [--deep FILE] [--rounds N] PKG SPEC:MODEL...");
  process.exit(2);
}
const { check } = require(path.resolve(pkg, "spock_wasm.js"));

function deep(n) {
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

function call(src, opts) {
  try {
    const d = JSON.parse(check(src, opts));
    delete d.seconds;
    return JSON.stringify(d);
  } catch (e) {
    return `THREW ${e.constructor.name}: ${String(e.message).slice(0, 100)}`;
  }
}

const good = cases.map(c => {
  const [file, model] = c.split(":");
  return { name: c, src: fs.readFileSync(file, "utf8"), opts: JSON.stringify({ model }) };
});
for (const g of good) g.before = call(g.src, g.opts);
let bad = 0;
for (let round = 1; round <= rounds; round++) {
  const src = deepFile ? fs.readFileSync(deepFile, "utf8") : deep(3000);
  const r = call(src, "{}");
  if (round <= 3 || round === rounds || !r.startsWith("THREW RangeError")) console.log(`overflow #${round}: ${r.slice(0, 80)}`);
  for (const g of good) {
    const after = call(g.src, g.opts);
    const same = after === g.before;
    if (!same) bad++;
    if (!same || round <= 3 || round === rounds) console.log(`  ${same ? "same" : "DIFF"} ${g.name}${same ? "" : ": " + after.slice(0, 100)}`);
  }
  if (bad) break;
}
console.log(`REUSE_AFTER_OVERFLOW ${bad} changed report(s)`);
process.exit(bad ? 1 : 0);
