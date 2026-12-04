// The module's instance after a call that doesn't return (RFD0011; the audit's P1-Z). Run
// `crates/spock_wasm/build.sh`, then `node --test crates/spock_wasm/js`.
import assert from "node:assert/strict";
import { test } from "node:test";
import * as bindings from "../pkg/spock_wasm.js";
import { check, initSync, trace } from "../pkg/spock.js";
import { chain, dieHard, module, spec, sweep, timeless } from "./common.mjs";

initSync({ module });
const model = { model: "die_hard" };
const open = '{"state": {}}\n';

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
    assert.deepEqual(timeless(checked.value), timeless(before));
    assert.deepEqual(timeless(check(spec)), timeless(before));
    assert.deepEqual(timeless(check(dieHard, model)), timeless(other));
    assert.deepEqual(timeless(withLittleStack(() => trace(spec, open)).value), timeless(traced));
    assert.deepEqual(timeless(trace(spec, open)), timeless(traced));
  }
});

test("running out of the engine's stack is a RangeError that says so, its error the cause", () => {
  // What V8 and JavaScriptCore throw, and SpiderMonkey, from inside the call: `toJSON` runs as
  // spock.js turns the options into JSON.
  const throwing = (error) => ({
    toJSON() {
      throw error;
    },
  });
  const internal = Object.assign(new Error("too much recursion"), { name: "InternalError" });
  for (const error of [new RangeError("Maximum call stack size exceeded."), internal]) {
    assert.throws(
      () => check(dieHard, throwing(error)),
      (thrown) =>
        thrown instanceof RangeError &&
        thrown.message.startsWith("spock ran out of the JavaScript engine's stack") &&
        thrown.cause === error,
    );
  }
  const other = new Error("not the stack");
  assert.throws(() => check(dieHard, throwing(other)), (thrown) => thrown === other);
  // And in a call into the module that runs out of V8's stack, nested 100 deep.
  const spec = chain(100);
  const report = check(spec);
  const { value, ended } = sweep(() => check(spec));
  assert.deepEqual(timeless(value), timeless(report));
  const said = ended.filter((e) => e instanceof RangeError && e.cause instanceof RangeError);
  assert.ok(said.length > 0, "some calls that ran out of the stack say so");
  assert.ok(ended.every((e) => e instanceof RangeError), "every call that stopped threw one");
});

test("text adds what the spock command prints, and the time is the host's", () => {
  const started = performance.now();
  const report = check(dieHard, { ...model, text: true });
  const ms = performance.now() - started;
  assert.ok(report.seconds > 0 && report.seconds * 1000 < ms, `${report.seconds} s of ${ms} ms`);
  assert.match(report.text, /^error: invariant State::not_solved is violated\n/);
  const time = `generated in ${report.seconds.toFixed(2)} s`;
  const summary = `die_hard: 14 distinct states, depth 7 (73 ${time})\n`;
  assert.ok(report.text.endsWith(`${summary}🖖 "Highly illogical." — Spock\n`), report.text);
  const { text, ...json } = report;
  assert.deepEqual(timeless(json), timeless(check(dieHard, model)), "the rest is the report");
  assert.equal("text" in check(dieHard, model), false, "text only when asked");
  const traced = trace(spec({ inv: "true" }), open, { text: true });
  assert.match(traced.text, /^m: ok, a behavior matches all 1 state of trace.jsonl/);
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
  assert.deepEqual(timeless(bindings.check(spec, "{}")), timeless(before));
  assert.equal(instance(), was, "the refusal's new instance answers");
});
