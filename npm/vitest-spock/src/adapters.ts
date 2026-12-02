import { afterAll, afterEach, beforeEach } from "vitest";
import { createCoverageTracker } from "./coverage.js";
import { formatConformanceFailure } from "./format.js";
import { checkTrace } from "./matcher.js";
import { createTrace } from "./trace.js";
import type { ConformOptions, Trace, TraceArgs, TraceLine, TraceState } from "./types.js";

/** A structured log object captured from `console`, Pino, Cloudflare Workers Logs, or OTel. */
export type LogRecord = Readonly<Record<string, unknown>>;

/** Maps an arbitrary structured log/span record into a `TraceLine`, or `null`/`undefined` to skip. */
export type RecordMapper<T = LogRecord> = (record: T) => TraceLine | null | undefined;

/** Destination accepting mapped `TraceLine`s (either a `Trace` builder or a callback/sink). */
export type TraceTarget =
  | Trace
  | Readonly<{
      push(line: TraceLine): unknown;
    }>
  | ((line: TraceLine) => unknown);

function emitToTarget(target: TraceTarget, line: TraceLine): void {
  if (typeof target === "function") {
    target(line);
  } else {
    target.push(line);
  }
}

function isPlainObject(v: unknown): v is Record<string, unknown> {
  return typeof v === "object" && v !== null && !Array.isArray(v);
}

/**
 * Default convention mapper for zero-instrumentation structured logs (Workers Logs, Pino,
 * `console.log({ ... })`, or OTel attributes):
 *
 * - Recognizes `{ event: "init", state: { ... } }` or `{ event: "init", x: 0, ... }`
 * - Recognizes `{ action: "incr", args: ["a"], state: { x: 1 } }` or `{ action: "incr", arg: "a", x: 1 }`
 * - Recognizes `{ state: { ... } }` (unlabeled observation)
 * - Strips common logger metadata keys (`level`, `time`, `timestamp`, `msg`, `message`,
 *   `target`, `pid`, `hostname`, `event`, `action`, `args`, `arg`, `spock`) when collecting
 *   flat state fields.
 * - Returns `null` for unrelated logs so noisy application logs are safely ignored.
 */
const IGNORED_META_KEYS = new Set([
  "level",
  "time",
  "timestamp",
  "ts",
  "msg",
  "message",
  "target",
  "logger",
  "service",
  "pid",
  "hostname",
  "event",
  "action",
  "args",
  "arg",
  "state",
  "spock",
]);

export function defaultRecordMapper(record: LogRecord): TraceLine | null {
  const event = typeof record["event"] === "string" ? record["event"] : undefined;
  const action = typeof record["action"] === "string" ? record["action"] : undefined;
  const rawState = isPlainObject(record["state"]) ? (record["state"] as TraceState) : undefined;

  let args: TraceArgs | undefined;
  if (Array.isArray(record["args"])) {
    args = record["args"] as TraceArgs;
  } else if (record["arg"] !== undefined) {
    args = [record["arg"]];
  }

  // Extract flat state fields when `state` wasn't passed as a nested object.
  const collectFlatState = (): TraceState | undefined => {
    const flat: Record<string, unknown> = {};
    let count = 0;
    for (const [k, v] of Object.entries(record)) {
      if (IGNORED_META_KEYS.has(k) || v === undefined) continue;
      flat[k] = v;
      count += 1;
    }
    return count > 0 ? flat : undefined;
  };

  if (event === "init") {
    const state = rawState ?? collectFlatState();
    return state !== undefined ? { state } : {};
  }

  if (action !== undefined && action.length > 0) {
    const state = rawState ?? collectFlatState();
    const line: { action: string; args?: TraceArgs; state?: TraceState } = { action };
    if (args !== undefined && args.length > 0) line.args = args;
    if (state !== undefined) line.state = state;
    return line;
  }

  if (rawState !== undefined) {
    return { state: rawState };
  }

  return null;
}

/** Options for [`captureConsole`]. */
export type ConsoleCaptureOptions = Readonly<{
  /** Console methods to intercept. Defaults to `["log", "info", "debug"]`. */
  methods?: readonly ("log" | "info" | "debug" | "warn")[] | undefined;
  /** Custom mapper from structured log objects to `TraceLine`s. Defaults to `defaultRecordMapper`. */
  mapper?: RecordMapper<LogRecord> | undefined;
  /** Optional target to forward lines to instead of (or in addition to) the returned `trace`. */
  target?: TraceTarget | undefined;
  /** Still forward intercepted calls to the original `console` methods. Defaults to `false`. */
  passthrough?: boolean | undefined;
}>;

/** Active console capture handle. Call `restore()` (or use `using`) when the test finishes. */
export interface ConsoleCapture {
  readonly trace: Trace;
  restore(): void;
  [Symbol.dispose](): void;
}

function tryExtractLogObject(args: readonly unknown[]): LogRecord | null {
  if (args.length === 0) return null;
  // Support `console.log({ ... })` and `console.log("msg", { ... })`
  for (const arg of args) {
    if (isPlainObject(arg)) return arg;
    if (typeof arg === "string") {
      const trimmed = arg.trim();
      if (trimmed.startsWith("{") && trimmed.endsWith("}")) {
        try {
          const parsed: unknown = JSON.parse(trimmed);
          if (isPlainObject(parsed)) return parsed;
        } catch {
          // Not JSON; keep checking remaining arguments.
        }
      }
    }
  }
  return null;
}

/**
 * Intercepts existing `console.log`/`info`/`debug` structured JSON logs (e.g. Cloudflare
 * Workers Logs, Pino JSON transport, or plain `console.log({ action, ... })`) with zero
 * changes to application code.
 *
 * Works in both Node and Cloudflare Workers (`workerd`) test environments.
 */
export function captureConsole(options?: ConsoleCaptureOptions | undefined): ConsoleCapture {
  const methods = options?.methods ?? (["log", "info", "debug"] as const);
  const mapper = options?.mapper ?? defaultRecordMapper;
  const passthrough = options?.passthrough ?? false;
  const trace = createTrace();
  const target = options?.target;

  const originals = new Map<string, (...args: unknown[]) => void>();
  const c = console as unknown as Record<string, (...args: unknown[]) => void>;

  for (const method of methods) {
    const orig = c[method];
    if (typeof orig !== "function") continue;
    originals.set(method, orig);
    c[method] = (...args: unknown[]): void => {
      const record = tryExtractLogObject(args);
      if (record !== null) {
        const mapped = mapper(record);
        if (mapped !== null && mapped !== undefined) {
          trace.push(mapped);
          if (target !== undefined) emitToTarget(target, mapped);
        }
      }
      if (passthrough) {
        orig.apply(console, args);
      }
    };
  }

  let restored = false;
  const restore = (): void => {
    if (restored) return;
    restored = true;
    for (const [method, orig] of originals) {
      c[method] = orig;
    }
  };

  return {
    trace,
    restore,
    [Symbol.dispose]: restore,
  };
}

/** Minimal structural OpenTelemetry span event shape (zero `@opentelemetry/*` dependency). */
export type OtelSpanEvent = Readonly<{
  name: string;
  attributes?: Readonly<Record<string, unknown>> | undefined;
}>;

/** Minimal structural OpenTelemetry `ReadableSpan` shape (zero `@opentelemetry/*` dependency). */
export type OtelReadableSpan = Readonly<{
  name: string;
  attributes: Readonly<Record<string, unknown>>;
  events?: readonly OtelSpanEvent[] | undefined;
}>;

/** Structural OpenTelemetry `SpanProcessor` compatible with `@opentelemetry/sdk-trace-base`. */
export interface OtelSpanProcessor {
  readonly trace: Trace;
  onStart(span: unknown, parentContext?: unknown): void;
  onEnd(span: OtelReadableSpan): void;
  forceFlush(): Promise<void>;
  shutdown(): Promise<void>;
}

/** Options for [`createOtelSpanProcessor`]. */
export type OtelProcessorOptions = Readonly<{
  /** Custom mapper from a completed OTel span to a `TraceLine` (or `null` to ignore). */
  mapSpan?: RecordMapper<OtelReadableSpan> | undefined;
  /** Custom mapper from a span event (`span.addEvent(...)`) to a `TraceLine`. */
  mapEvent?: ((event: OtelSpanEvent, span: OtelReadableSpan) => TraceLine | null | undefined) | undefined;
  /** Optional target to forward lines to in addition to the processor's `trace`. */
  target?: TraceTarget | undefined;
}>;

function defaultMapOtelSpan(span: OtelReadableSpan): TraceLine | null {
  const attrs = span.attributes;
  // First try the explicit record convention on attributes (`event`, `action`, `state`, ...).
  const direct = defaultRecordMapper(attrs);
  if (direct !== null) return direct;

  // Otherwise treat `spock.action` or `spock.init` attributes, or `span.name` + `state.*` attrs.
  const spockInit = attrs["spock.init"] === true || span.name === "init";
  const spockAction =
    typeof attrs["spock.action"] === "string" ? (attrs["spock.action"] as string) : undefined;

  const state: Record<string, unknown> = {};
  let hasState = false;
  for (const [k, v] of Object.entries(attrs)) {
    if (k.startsWith("state.")) {
      state[k.slice("state.".length)] = v;
      hasState = true;
    } else if (k.startsWith("spock.state.")) {
      state[k.slice("spock.state.".length)] = v;
      hasState = true;
    }
  }

  let args: TraceArgs | undefined;
  const rawArgs = attrs["spock.args"] ?? attrs["args"];
  if (Array.isArray(rawArgs)) {
    args = rawArgs as TraceArgs;
  } else if (attrs["spock.arg"] !== undefined) {
    args = [attrs["spock.arg"]];
  }

  if (spockInit) {
    return hasState ? { state } : {};
  }
  if (spockAction !== undefined) {
    const line: { action: string; args?: TraceArgs; state?: TraceState } = { action: spockAction };
    if (args !== undefined && args.length > 0) line.args = args;
    if (hasState) line.state = state;
    return line;
  }
  if (hasState) {
    const line: { action: string; args?: TraceArgs; state?: TraceState } = { action: span.name };
    if (args !== undefined && args.length > 0) line.args = args;
    line.state = state;
    return line;
  }
  return null;
}

/**
 * Creates a structural OpenTelemetry `SpanProcessor` (zero `@opentelemetry/*` dependency,
 * safe in both Node and Cloudflare Workers) that converts existing OTel spans and span
 * events into a `spock` trace automatically.
 */
export function createOtelSpanProcessor(
  options?: OtelProcessorOptions | undefined,
): OtelSpanProcessor {
  const trace = createTrace();
  const mapSpan = options?.mapSpan ?? defaultMapOtelSpan;
  const mapEvent = options?.mapEvent;
  const target = options?.target;

  const record = (line: TraceLine | null | undefined): void => {
    if (line === null || line === undefined) return;
    trace.push(line);
    if (target !== undefined) emitToTarget(target, line);
  };

  return {
    trace,
    onStart(): void {
      // Captured on span completion so attributes added during execution are present.
    },
    onEnd(span: OtelReadableSpan): void {
      if (span.events !== undefined && span.events.length > 0) {
        for (const ev of span.events) {
          if (mapEvent !== undefined) {
            record(mapEvent(ev, span));
          } else if (ev.attributes !== undefined) {
            record(defaultRecordMapper({ event: ev.name, ...ev.attributes }));
          }
        }
      }
      record(mapSpan(span));
    },
    async forceFlush(): Promise<void> {},
    async shutdown(): Promise<void> {},
  };
}

/** Minimal structural Cloudflare Workers `TailItem` shape (`wrangler tail --format json` / Tail Workers). */
export type WorkersTailLog = Readonly<{
  message?: readonly unknown[] | undefined;
  level?: string | undefined;
  timestamp?: number | undefined;
}>;

export type WorkersTailItem = Readonly<{
  logs?: readonly WorkersTailLog[] | undefined;
}>;

/**
 * Extracts a `spock` [`Trace`] from Cloudflare Workers `TailItem[]` logs (produced by a Tail
 * Worker or `wrangler tail --format json`), turning existing `console.log({ ... })` Workers
 * Logs directly into conformance traces with zero manual instrumentation.
 */
export function fromWorkersTail(
  items: readonly WorkersTailItem[],
  mapper: RecordMapper<LogRecord> = defaultRecordMapper,
): Trace {
  const trace = createTrace();
  for (const item of items) {
    if (item.logs === undefined) continue;
    for (const entry of item.logs) {
      if (entry.message === undefined) continue;
      const record = tryExtractLogObject(entry.message);
      if (record === null) continue;
      const line = mapper(record);
      if (line !== null && line !== undefined) {
        trace.push(line);
      }
    }
  }
  return trace;
}

/** Options for [`autoVerifyConsole`], enabling zero-boilerplate closed-loop trace checks in Vitest. */
export type AutoVerifyConsoleOptions = Readonly<{
  /** Path to the `.spock` specification. */
  spec: string;
  /** Optional model name inside the `.spock` spec. */
  model?: string | undefined;
  /** Console methods to intercept. Defaults to `["log", "info", "debug"]`. */
  methods?: readonly ("log" | "info" | "debug" | "warn")[] | undefined;
  /** Custom mapper from structured log objects to `TraceLine`s. Defaults to `defaultRecordMapper`. */
  mapper?: RecordMapper<LogRecord> | undefined;
  /** Forward intercepted calls to the original console. Defaults to `true`. */
  passthrough?: boolean | undefined;
  /** Require every leaf action reachable from `model.next` across the suite. */
  requireAllActions?: boolean | undefined;
  /** Suite-level action coverage requirement checked in `afterAll`. */
  requireActions?: readonly string[] | undefined;
  /** Require every `State` field to be observed across the suite. */
  requireAllFields?: boolean | undefined;
  /** Suite-level state-field coverage requirement checked in `afterAll`. */
  requireFields?: readonly string[] | undefined;
  /** Suite-level stutter budget checked in `afterAll`. */
  maxStutters?: number | undefined;
  /** Fail `afterAll` if zero tests emitted any trace events. Defaults to `false`. */
  requireAnyTrace?: boolean | undefined;
  /** Timeout passed to `spock trace`. */
  timeoutMs?: number | undefined;
  /** Missing-binary policy passed to `spock trace`. */
  onMissingBinary?: ConformOptions["onMissingBinary"];
}>;

/**
 * Installs Vitest `beforeEach`/`afterEach`/`afterAll` hooks that automatically capture
 * existing structured `console` JSON logs during every test and validate each non-empty
 * trace against `spec` via `spock trace` — zero changes to application code or test bodies.
 *
 * Works in both Node and Cloudflare Workers (`workerd`) Vitest suites.
 */
export function autoVerifyConsole(options: AutoVerifyConsoleOptions): void {
  const tracker = createCoverageTracker();
  let active: ConsoleCapture | undefined;

  beforeEach(() => {
    active = captureConsole({
      methods: options.methods,
      mapper: options.mapper,
      passthrough: options.passthrough ?? true,
    });
  });

  afterEach(async () => {
    const cap = active;
    active = undefined;
    if (cap === undefined) return;
    cap.restore();
    const lines = cap.trace.lines();
    if (lines.length === 0) return;

    const report = await checkTrace(cap.trace, options.spec, {
      model: options.model,
      timeoutMs: options.timeoutMs,
      onMissingBinary: options.onMissingBinary,
    });
    if (report.outcome.kind !== "matches") {
      throw new Error(formatConformanceFailure(report, lines, false));
    }
    tracker.record(report, lines);
  });

  afterAll(() => {
    const snap = tracker.snapshot();
    if (options.requireAnyTrace && snap.traces === 0) {
      throw new Error(
        `vitest-spock autoVerifyConsole: zero tests emitted trace events for ${options.spec}`,
      );
    }
    if (
      snap.traces > 0 &&
      (options.requireAllActions === true ||
        options.requireActions !== undefined ||
        options.requireAllFields === true ||
        options.requireFields !== undefined ||
        options.maxStutters !== undefined)
    ) {
      tracker.assertCoverage({
        requireAllActions: options.requireAllActions,
        requireActions: options.requireActions,
        requireAllFields: options.requireAllFields,
        requireFields: options.requireFields,
        maxStutters: options.maxStutters,
      });
    }
  });
}
