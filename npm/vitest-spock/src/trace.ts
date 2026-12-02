import type { SpockSession, Trace, TraceArgs, TraceInput, TraceLine, TraceState } from "./types.js";

function assertValidTraceValue(value: unknown, path: string, lineNumber?: number): void {
  const where = lineNumber !== undefined ? `trace line ${lineNumber} (${path})` : path;
  if (value === undefined) {
    throw new TypeError(
      `vitest-spock: ${where} is undefined (JSON.stringify would drop it and spock trace treats missing fields as wildcards)`,
    );
  }
  if (typeof value === "number" && !Number.isFinite(value)) {
    throw new RangeError(
      `vitest-spock: ${where} is ${String(value)} (JSON.stringify would encode it as null and spock trace treats null as a wildcard)`,
    );
  }
  if (typeof value === "function" || typeof value === "symbol") {
    throw new TypeError(
      `vitest-spock: ${where} is a ${typeof value}, which cannot be serialized to a spock trace`,
    );
  }
  if (Array.isArray(value)) {
    for (let i = 0; i < value.length; i += 1) {
      assertValidTraceValue(value[i], `${path}[${i}]`, lineNumber);
    }
    return;
  }
  if (typeof value === "object" && value !== null) {
    for (const key of Object.keys(value as Record<string, unknown>)) {
      assertValidTraceValue((value as Record<string, unknown>)[key], `${path}.${key}`, lineNumber);
    }
  }
}

/**
 * Validates that a `TraceLine` contains no `NaN`, `±Infinity`, `undefined`, `function`, or
 * `symbol` values inside `state` or `args`, preventing JS `JSON.stringify` from silently
 * turning broken runtime values into `null` or omitted wildcards.
 */
export function validateTraceLine(line: TraceLine, lineNumber?: number): void {
  if (line.args !== undefined) {
    assertValidTraceValue(line.args, "args", lineNumber);
  }
  if (line.state !== undefined) {
    assertValidTraceValue(line.state, "state", lineNumber);
  }
}

/** Serialize trace lines to NDJSON expected by `spock trace`, rejecting non-JSON runtime values. */
export function toNdjson(lines: readonly TraceLine[]): string {
  if (lines.length === 0) return "";
  return `${lines
    .map((line, i) => {
      validateTraceLine(line, i + 1);
      return JSON.stringify(line);
    })
    .join("\n")}\n`;
}

/** Type guard for a live host-collected `SpockSession`. */
export function isSpockSession(value: unknown): value is SpockSession {
  return (
    typeof value === "object" &&
    value !== null &&
    "__spockSession" in value &&
    (value as { __spockSession?: unknown }).__spockSession === true
  );
}

/** Type guard for a `Trace` builder created by `createTrace()`. */
export function isTraceBuilder(value: unknown): value is Trace {
  return (
    typeof value === "object" &&
    value !== null &&
    "toNdjson" in value &&
    typeof (value as { toNdjson?: unknown }).toNdjson === "function" &&
    "lines" in value &&
    typeof (value as { lines?: unknown }).lines === "function"
  );
}

/** Convert a `Trace`, `TraceLine[]`, or raw NDJSON string into `{ ndjson, lines }`. */
export function normalizeTraceInput(input: Exclude<TraceInput, SpockSession>): {
  ndjson: string;
  lines: readonly TraceLine[];
} {
  if (typeof input === "string") {
    const trimmed = input.trim();
    const lines: TraceLine[] = [];
    if (trimmed.length > 0) {
      for (const raw of trimmed.split(/\r?\n/)) {
        if (raw.trim().length === 0) continue;
        try {
          lines.push(JSON.parse(raw) as TraceLine);
        } catch {
          // Leave parse errors to `spock trace`, which reports exact line numbers.
        }
      }
    }
    return { ndjson: trimmed.length === 0 ? "" : `${trimmed}\n`, lines };
  }
  if (isTraceBuilder(input)) {
    const lines = input.lines();
    return { ndjson: toNdjson(lines), lines };
  }
  if (Array.isArray(input)) {
    return { ndjson: toNdjson(input), lines: input };
  }
  throw new TypeError(
    "Expected a Trace (from createTrace()), SpockSession, TraceLine[], or NDJSON string",
  );
}

class TraceBuilder implements Trace {
  readonly #lines: TraceLine[] = [];

  constructor(initialState?: TraceState | undefined) {
    if (initialState !== undefined) {
      this.#lines.push({ state: initialState });
    }
  }

  init(state: TraceState): this {
    this.#lines.push({ state });
    return this;
  }

  step(
    action: string,
    argsOrState?: TraceArgs | TraceState | undefined,
    state?: TraceState | undefined,
  ): this {
    if (argsOrState === undefined) {
      this.#lines.push(state === undefined ? { action } : { action, state });
      return this;
    }
    if (Array.isArray(argsOrState)) {
      const line: TraceLine =
        state === undefined
          ? { action, args: argsOrState }
          : { action, args: argsOrState, state };
      this.#lines.push(line);
      return this;
    }
    // `argsOrState` is a state snapshot object.
    this.#lines.push({ action, state: argsOrState as TraceState });
    return this;
  }

  saw(state: TraceState): this {
    this.#lines.push({ state });
    return this;
  }

  push(line: TraceLine): this {
    this.#lines.push(line);
    return this;
  }

  lines(): readonly TraceLine[] {
    return [...this.#lines];
  }

  toNdjson(): string {
    return toNdjson(this.#lines);
  }

  get length(): number {
    return this.#lines.length;
  }

  clear(): this {
    this.#lines.length = 0;
    return this;
  }
}

/**
 * Create an in-memory trace recorder for conformance testing against a `.spock` spec.
 *
 * Optionally pass `initialState` to immediately record line 1 (`{ state: initialState }`).
 */
export function createTrace(initialState?: TraceState | undefined): Trace {
  return new TraceBuilder(initialState);
}
