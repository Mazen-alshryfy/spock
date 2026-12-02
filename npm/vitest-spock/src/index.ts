export { formatConformanceFailure } from "./format.js";
export {
  checkTrace,
  getSpockTransport,
  registerSpockMatchers,
  registerSpockTransport,
  toConformTo,
} from "./matcher.js";
export {
  createTrace,
  isSpockSession,
  isTraceBuilder,
  normalizeTraceInput,
  toNdjson,
} from "./trace.js";
export type {
  ConformOptions,
  MatchedStep,
  MissingBinaryPolicy,
  SpockLocation,
  SpockSession,
  SpockTransport,
  Trace,
  TraceArgs,
  TraceCheckRequest,
  TraceDifference,
  TraceInput,
  TraceLine,
  TraceMiss,
  TraceOutcome,
  TraceReport,
  TraceState,
  TraceStep,
  TraceWhy,
} from "./types.js";
