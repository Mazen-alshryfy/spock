// wasm-bindgen's bindings without js/spock.js, after a call that stopped in the module (RFD0011;
// the audit's P1-Z). Run `crates/spock_wasm/build.sh`, then `node --test crates/spock_wasm/js`.
//
// In a file of its own, so that its process makes no calls before it: after the thousands of
// calls of spock.test.mjs, V8 has optimized the module, whose frames then take so little of
// the stack that every call that runs out of it does so in the bindings' JavaScript, and none
// stops in the module.
import assert from "node:assert/strict";
import { test } from "node:test";
import * as bindings from "../pkg/spock_wasm.js";
import { deepest, module, timeless, withLittleStack } from "./common.mjs";

bindings.initSync({ module });

/** The instance the bindings call: `initSync` gives the one it has. */
const instance = () => bindings.initSync();

test("the bindings refuse the call after one that stopped in the module, then get a new instance", () => {
  const spec = deepest((source) => JSON.parse(bindings.check(source, "{}")));
  const before = bindings.check(spec, "{}");
  assert.throws(() => withLittleStack(() => bindings.check(spec, "{}")), {
    message: /stopped without returning/,
  });
  const was = instance();
  assert.deepEqual(timeless(bindings.check(spec, "{}")), timeless(before));
  assert.equal(instance(), was, "the refusal's new instance answers");
});
