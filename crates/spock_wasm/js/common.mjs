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

/** A spec whose invariant is a `||` of `n` terms, which the module's frames nest `n` deep. */
export const chain = (n) =>
  spec({ inv: Array.from({ length: n }, (_, i) => `self.x == ${i % 2}`).join(" || ") });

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
