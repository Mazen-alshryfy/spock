// The module's instance after a call that doesn't return (RFD0011; the audit's P1-Z). Run
// `crates/spock_wasm/build.sh`, then `node --test crates/spock_wasm/js`.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import * as bindings from "../pkg/spock_wasm.js";
import { check, initSync, trace } from "../pkg/spock.js";

const pkg = new URL("../pkg/", import.meta.url);
initSync({ module: readFileSync(new URL("spock_wasm_bg.wasm", pkg)) });
const dieHard = readFileSync(new URL("../../../specs/die_hard.spock", import.meta.url), "utf8");
const model = { model: "die_hard" };
const open = '{"state": {}}\n';

/** A spec of two states, whose step ends in `step` and whose invariant is `inv`. */
function spec({ step = "Self { ..self, k: 1 }", inv }) {
  return `struct State { x: 0..=1, k: 0..=1 }
impl State {
    action init() -> State { State { x: 0, k: 0 } }
    action b(self) -> State { require self.k < 1; ${step} }
    fn inv(self) -> Bool { ${inv} }
}
model m { init = State::init; next = State::b; invariants = [State::inv]; deadlock = false; }
`;
}

/** A spec whose invariant is a `||` of `n` terms, which the module's frames nest `n` deep. */
const chain = (n) =>
  spec({ inv: Array.from({ length: n }, (_, i) => `self.x == ${i % 2}`).join(" || ") });

/** `n` lets, each bound to the one before it, the first to `first`. */
const lets = (n, first) =>
  Array.from({ length: n }, (_, i) => `let v${i} = ${i ? `v${i - 1}` : first};`).join(" ");

/**
 * Sources nested deeper than the front end takes, a shape each (the audit's P1-X and P1-Z),
 * and what its error says is nested.
 */
const deep = 5000;
const tooDeep = {
  "an || chain": [chain(deep), "expression"],
  "a fn's lets": [spec({ inv: `${lets(deep, "self.x")} v${deep - 1} <= 1` }), "expression"],
  "an action's lets": [
    spec({ step: `${lets(deep, "self.k")} Self { ..self, k: v${deep - 1} + 1 }`, inv: "true" }),
    "expression",
  ],
  "a type": [`struct State { x: ${"Set<".repeat(deep)}0..=1${">".repeat(deep)} }`, "type"],
  "a pattern": [
    `fn f(x: Int) -> Bool { match x { ${"Some(".repeat(deep)}x${")".repeat(deep)} => true } }`,
    "pattern",
  ],
};

/** The instance the bindings call: `initSync` gives the one it has. */
const instance = () => initSync();

/**
 * `call`, made with V8's stack nearly used up: from as deep as JavaScript goes, then with a
 * frame more room each time, until it returns. The calls before it throw RangeError, in the
 * bindings' JavaScript or in the module's frames, which is the case that leaves the module's
 * memory as it was in the middle of the call. What it returned, and how many threw.
 */
function withLittleStack(call) {
  let overflows = 0;
  const down = () => {
    try {
      const below = down();
      if (below !== undefined) return below;
    } catch (error) {
      if (!(error instanceof RangeError)) throw error;
    }
    try {
      return { value: call() };
    } catch (error) {
      if (!(error instanceof RangeError)) throw error;
      overflows++;
      return undefined;
    }
  };
  return { ...down(), overflows };
}

test("calls that run out of V8's stack throw, and every call after them answers as before", () => {
  // Nested 100 deep, the module needs enough of the stack that some calls run out of it in
  // the module's frames, not only in the bindings' JavaScript.
  const spec = chain(100);
  const before = check(spec);
  assert.equal(before.outcome.kind, "ok");
  const traced = trace(spec, open);
  assert.equal(traced.outcome.kind, "matches");
  const other = check(dieHard, model);
  assert.equal(other.outcome.kind, "invariant");
  for (let round = 0; round < 3; round++) {
    const was = instance();
    const checked = withLittleStack(() => check(spec));
    assert.ok(checked.overflows > 0, "some calls ran out of stack");
    assert.notEqual(instance(), was, "a new instance after them");
    assert.deepEqual(checked.value, before);
    assert.deepEqual(check(spec), before);
    assert.deepEqual(check(dieHard, model), other);
    assert.deepEqual(withLittleStack(() => trace(spec, open)).value, traced);
    assert.deepEqual(trace(spec, open), traced);
  }
});

test("options the module can't read throw a SpockError, and the instance stays", () => {
  const was = instance();
  assert.throws(() => check(dieHard, { modle: "die_hard" }), {
    name: "SpockError",
    message: /unknown field `modle`/,
  });
  assert.throws(() => trace(dieHard, "", { maxStates: -1 }), { name: "SpockError" });
  assert.equal(instance(), was);
  assert.equal(check(dieHard, model).outcome.kind, "invariant");
});

test("a spec nested too deep is an error the report gives, and the instance stays", () => {
  const was = instance();
  for (const [shape, [source, what]] of Object.entries(tooDeep)) {
    const report = check(source);
    assert.equal(report.outcome.kind, "error", shape);
    const says = new RegExp(`^${what} is nested deeper than \\d+ levels`);
    assert.match(report.outcome.message, says, shape);
  }
  assert.equal(instance(), was);
});

test("the bindings refuse the call after one that stopped in the module, then get a new instance", () => {
  const spec = chain(100);
  const before = bindings.check(spec, "{}");
  assert.throws(() => withLittleStack(() => bindings.check(spec, "{}")), {
    message: /stopped without returning/,
  });
  const was = instance();
  assert.equal(bindings.check(spec, "{}"), before);
  assert.equal(instance(), was, "the refusal's new instance answers");
});
