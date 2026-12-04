// wasm-bindgen's bindings without js/spock.js, called with V8's stack nearly used up (RFD0011;
// the audit's P2-AW). Run `crates/spock_wasm/build.sh`, then `node --test crates/spock_wasm/js`.
//
// In a file of its own, so that its process makes no calls before it: after the thousands of
// calls of spock.test.mjs, the stack's layout no longer shows the case. The sweeps stop calls in
// the module and refuse the calls after them. With chains nested deep in the engine they also
// lost the request for a new instance, and failed without the fix; now that the engine compiles
// a chain in a loop, they don't, and the unit tests of `Call` and `Allocating` catch the bug.
import assert from "node:assert/strict";
import { test } from "node:test";
import * as bindings from "../pkg/spock_wasm.js";
import { deepest, dieHard, module, sweep, timeless } from "./common.mjs";

bindings.initSync({ module });

test("the bindings run no call on an instance a call stopped in, however little stack", () => {
  // A refusal used to clear the module's mark, and where V8's stack ran out as it asked for a
  // new instance, the call after it ran on the old one. Each call that stopped left the stack
  // pointer lower, until it left the module's memory and every call trapped.
  const model = JSON.stringify({ model: "die_hard" });
  const before = bindings.check(dieHard, model);
  const spec = deepest((source) => JSON.parse(bindings.check(source, "{}")));
  const report = bindings.check(spec, "{}");
  for (let round = 0; round < 2; round++) {
    const { value, ended } = sweep(() => bindings.check(spec, "{}"));
    const refused = ended.filter((e) => /stopped without returning/.test(String(e?.message)));
    assert.ok(refused.length > 0, `round ${round}: calls stopped in the module, and were refused`);
    const traps = ended.filter((e) => e instanceof WebAssembly.RuntimeError);
    assert.deepEqual(traps.map((e) => e.message), [], `round ${round}: no call traps`);
    const answer = `round ${round}: the call that returned answers as before`;
    assert.deepEqual(timeless(value), timeless(report), answer);
    const again = timeless(bindings.check(dieHard, model));
    assert.deepEqual(again, timeless(before), "die_hard answers as before");
  }
});
