export {
  createCoverageTracker,
  evaluateCoverage,
  extractTraceCoverage,
} from "./coverage.js";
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
  CoverageRequirement,
  CoverageResult,
  CoverageSnapshot,
  CoverageTracker,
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
