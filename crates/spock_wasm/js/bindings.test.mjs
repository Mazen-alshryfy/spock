// wasm-bindgen's bindings without js/spock.js, called with V8's stack nearly used up (RFD0011;
// the audit's P2-AW). Run `crates/spock_wasm/build.sh`, then `node --test crates/spock_wasm/js`.
//
// In a file of its own, so that its process makes no calls before it: after the thousands of
// calls of spock.test.mjs, the stack's layout no longer shows the case, and the test passed
// without the fix. Here it failed without it, in each of three runs.
import assert from "node:assert/strict";
import { test } from "node:test";
import * as bindings from "../pkg/spock_wasm.js";
import { chain, dieHard, module, sweep, timeless } from "./common.mjs";

bindings.initSync({ module });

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
    const answer = `chain(${n}): the call that returned answers as before`;
    assert.deepEqual(timeless(value), timeless(report), answer);
    const again = timeless(bindings.check(dieHard, model));
    assert.deepEqual(again, timeless(before), "die_hard answers as before");
  }
});
