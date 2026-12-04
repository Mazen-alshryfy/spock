// What the module's tests share: the module, the specs they check, and specs they make.
import { readFileSync } from "node:fs";

/** The compiled module, as `crates/spock_wasm/build.sh` builds it. */
export const module = readFileSync(new URL("../pkg/spock_wasm_bg.wasm", import.meta.url));

/** specs/die_hard.spock, whose one model is `die_hard`. */
export const dieHard = readFileSync(
  new URL("../../../specs/die_hard.spock", import.meta.url),
  "utf8",
);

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
