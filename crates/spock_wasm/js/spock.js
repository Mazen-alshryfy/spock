// spock in wasm, for JavaScript (RFD0011): check and trace, on an instance of the module that
// is replaced after any call that stops in a way the module didn't choose.
//
// A trap, or V8 running out of its own stack (a RangeError, as when a caller with little of
// it left calls the module), unwinds the module's frames without their epilogues, and leaves
// its memory as it was in the middle of the call: its stack pointer, its allocator, whatever
// else the call was changing. A later call on it could fail, or answer wrong. So after any
// exception but the module's own, a SpockError, which it throws having returned as it should,
// this makes a new instance before it rethrows, and no call runs until it has one. The
// bindings in spock_wasm.js refuse a call into an instance that wasn't replaced, where they
// still can.
import init, {
  __wbg_reset_state as reset,
  check as checkText,
  initSync,
  trace as traceText,
} from "./spock_wasm.js";

export { init as default, initSync };

/**
 * Checks a model of `source`, a `.spock` file's text, and returns the report
 * `spock check --json` prints. `options`: `path`, the spec's path in the report
 * (`spec.spock` unless given), `model`, which a spec with one model needn't name, and
 * `maxDistinct`.
 */
export function check(source, options = {}) {
  return JSON.parse(guarded(() => checkText(source, JSON.stringify(options))));
}

/**
 * Checks `trace`, JSON lines as `spock trace` reads them, against a model of `source`
 * (RFD0008), and returns the report `spock trace --json` prints. `options`: `path`,
 * `tracePath` (`trace.jsonl` unless given), `model` and `maxStates`.
 */
export function trace(source, trace, options = {}) {
  return JSON.parse(guarded(() => traceText(source, trace, JSON.stringify(options))));
}

/** Whether the instance is one a call didn't return from: making a new one failed. */
let stale = false;

function guarded(call) {
  if (stale) renew();
  try {
    return call();
  } catch (error) {
    if (error?.name !== "SpockError") {
      stale = true;
      try {
        renew();
      } catch {
        // Out of stack or memory for a new instance, or not initialized: the next call
        // tries again before it runs, and throws if it can't.
      }
    }
    throw error;
  }
}

function renew() {
  reset();
  stale = false;
}
