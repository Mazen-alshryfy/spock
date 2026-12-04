// spock in wasm, for JavaScript (RFD0011): check and trace, on an instance of the module that
// is replaced after any call that stops in a way the module didn't choose (see spock.js).
export { default, initSync } from "./spock_wasm.js";
export type { InitInput, InitOutput, SyncInitInput } from "./spock_wasm.js";

export interface CheckOptions {
  /** The spec's path in the report: `spec.spock` unless given. */
  path?: string;
  /** The model to check, which a spec with one model needn't name. */
  model?: string;
  /** Stop with an error once this many distinct states are found, as `--max-distinct` does. */
  maxDistinct?: number;
}

export interface TraceOptions {
  /** The spec's path in the report: `spec.spock` unless given. */
  path?: string;
  /** The trace's path in the report: `trace.jsonl` unless given. */
  tracePath?: string;
  /** The model to check the trace against, which a spec with one model needn't name. */
  model?: string;
  /** Stop with an error when the run could be in more states than this, as `--max-states` does. */
  maxStates?: number;
}

/** A report, as `spock check --json` or `spock trace --json` prints it. */
export type Report = Record<string, unknown>;

/**
 * Checks a model of `source`, a `.spock` file's text. Throws a `SpockError` for options it
 * can't read, and keeps the instance. After any other exception, the next call gets a new one.
 * One that ran out of the JavaScript engine's stack is a `RangeError` that says so, with the
 * engine's own as its `cause`: a spec nested deep can, in Safari's Workers.
 */
export function check(source: string, options?: CheckOptions): Report;

/**
 * Checks `trace`, JSON lines as `spock trace` reads them, against a model of `source`. Throws as
 * `check` does.
 */
export function trace(source: string, trace: string, options?: TraceOptions): Report;
