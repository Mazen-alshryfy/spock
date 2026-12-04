// wasm-bindgen's bindings without js/spock.js, called with V8's stack nearly used up (RFD0011;
// the audit's P2-AW). Run `crates/spock_wasm/build.sh`, then `node --test crates/spock_wasm/js`.
//
// In a file of its own, so that its process makes no calls before it: after the thousands of
// calls of spock.test.mjs, the stack's layout no longer shows the case, and the test passed
// without the fix. Here it failed without it, in each of three runs.
import assert from "node:assert/strict";
import { test } from "node:test";
import * as bindings from "../pkg/spock_wasm.js";
import { chain, dieHard, module } from "./common.mjs";

bindings.initSync({ module });

/**
 * `call`, made with V8's stack nearly used up: from as deep as JavaScript goes, then with a
 * frame more room each time, until it returns. What it returned, and the exception of each
 * call before it, kept as it is until the sweep is over, since near the end of the stack even
 * `instanceof` or a regular expression throws.
 */
function sweep(call) {
  const ended = new Array(100_000).fill(undefined);
  let n = 0;
  const down = () => {
    try {
      const below = down();
      if (below !== undefined) return below;
    } catch {
      // Out of stack for the next frame, or for keeping a call's exception.
    }
    try {
      return { value: call() };
    } catch (error) {
      ended[n++] = error;
      return undefined;
    }
  };
  return { ...down(), ended: ended.slice(0, n) };
}

test("the bindings run no call on an instance a call stopped in, however little stack", () => {
  // A refusal used to clear the module's mark, and where V8's stack ran out as it asked for a
  // new instance, the call after it ran on the old one. Each call that stopped left the stack
  // pointer lower, until it left the module's memory and every call trapped.
  const model = JSON.stringify({ model: "die_hard" });
  const before = bindings.check(dieHard, model);
  for (const n of [50, 100]) {
    const spec = chain(n);
    const report = bindings.check(spec, "{}");
    const { value, ended } = sweep(() => bindings.check(spec, "{}"));
    const traps = ended.filter((e) => e instanceof WebAssembly.RuntimeError);
    assert.deepEqual(traps.map((e) => e.message), [], `chain(${n}): no call traps`);
    assert.equal(value, report, `chain(${n}): the call that returned answers as before`);
    assert.equal(bindings.check(dieHard, model), before, "die_hard answers as before");
  }
});
