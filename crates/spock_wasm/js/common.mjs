// What the module's tests share: the module, the specs they check, and specs they make.
import { readFileSync } from "node:fs";

/** The compiled module, as `crates/spock_wasm/build.sh` builds it. */
export const module = readFileSync(new URL("../pkg/spock_wasm_bg.wasm", import.meta.url));

/** specs/die_hard.spock, whose one model is `die_hard`. */
export const dieHard = readFileSync(
  new URL("../../../specs/die_hard.spock", import.meta.url),
  "utf8",
);

/**
 * `report`, a report or its JSON text, without its time, which differs from call to call, and
 * without the time in its text.
 */
export function timeless(report) {
  const { seconds, ...rest } = typeof report === "string" ? JSON.parse(report) : report;
  if (typeof rest.text === "string") rest.text = rest.text.replace(/generated in \S+ s/, "");
  return rest;
}

/** A spec of two states, whose step ends in `step` and whose invariant is `inv`. */
export function spec({ step = "Self { ..self, k: 1 }", inv }) {
  return `struct State { x: 0..=1, k: 0..=1 }
impl State {
    action init() -> State { State { x: 0, k: 0 } }
    action b(self) -> State { require self.k < 1; ${step} }
    fn inv(self) -> Bool { ${inv} }
}
model m { init = State::init; next = State::b; invariants = [State::inv]; deadlock = false; }
`;
}

/**
 * A spec whose invariant is a `||` of `n` terms, which the front end and the engine take in a
 * loop.
 */
export const chain = (n) =>
  spec({ inv: Array.from({ length: n }, (_, i) => `self.x == ${i % 2}`).join(" || ") });

/** A spec whose invariant is `if`s nested `n` deep, which the module's frames nest `n` deep. */
export const nested = (n) =>
  spec({ inv: `${"if true { ".repeat(n)}self.x <= 1${" } else { false }".repeat(n)}` });

/**
 * `nested(n)` for the largest `n` the module takes, asking `check` for each report: the most of
 * the stack a spec this small needs. Calls made with V8's stack nearly used up then run out of
 * it in the module's frames, not only in the bindings' JavaScript, even once V8 has optimized
 * the module and its frames take less: `nested(50)` stops none in the module then.
 */
export function deepest(check) {
  const tooDeep = (n) => /nested deeper/.test(String(check(nested(n)).outcome.message ?? ""));
  let [ok, over] = [1, 512];
  while (over - ok > 1) {
    const n = (ok + over) >> 1;
    if (tooDeep(n)) over = n;
    else ok = n;
  }
  return nested(ok);
}

/**
 * `call`, made with the engine's stack nearly used up: from as deep as JavaScript goes, then
 * with a frame more room each time, until it returns. What it returned, and the exception of
 * each call before it, kept as it is until the sweep is over, since near the end of the stack
 * even `instanceof` or a regular expression throws.
 */
export function sweep(call) {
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

/**
 * `call`, made with V8's stack nearly used up: from as deep as JavaScript goes, then with a
 * frame more room each time, until it returns. The calls before it throw RangeError, in the
 * bindings' JavaScript or in the module's frames, which is the case that leaves the module's
 * memory as it was in the middle of the call. What it returned, and how many threw.
 */
export function withLittleStack(call) {
  let overflows = 0;
  const down = () => {
    try {
      const below = down();
      if (below !== undefined) return below;
    } catch (error) {
      if (!(error instanceof RangeError)) throw error;
    }
    try {
      return { value: call() };
    } catch (error) {
      if (!(error instanceof RangeError)) throw error;
      overflows++;
      return undefined;
    }
  };
  return { ...down(), overflows };
}

/** The 64 KiB pages the module's memory stops at: 2 GiB (`.cargo/config.toml`). */
export const MAX_PAGES = 32768;

/**
 * Grows the memory of the instance `exports` is of as far as it goes, none of it the
 * allocator's, which then has none to grow into, as after a check that used 2 GiB. The pages
 * stay untouched, so the process holds no more for them. Returns the memory.
 */
export function starve(exports) {
  const { memory } = exports;
  memory.grow(MAX_PAGES - memory.buffer.byteLength / 65536);
  return memory;
}

/** A model of a million states, more than an instance's allocator has free after a few checks. */
export const million = `struct State { a: 0..=999, b: 0..=999 }
impl State {
    action init() -> State { State { a: 0, b: 0 } }
    action ia(self) -> State { Self { ..self, a: (self.a + 1) % 1000 } }
    action ib(self) -> State { Self { ..self, b: (self.b + 1) % 1000 } }
    action next(self) -> State { any { self.ia(), self.ib() } }
}
model m { init = State::init; next = State::next; }
`;
