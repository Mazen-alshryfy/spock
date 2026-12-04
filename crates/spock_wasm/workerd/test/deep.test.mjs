// The most deeply nested specs the module takes check in workerd, whose stack the module's
// frames share with V8's, as in a browser (RFD0011). The shapes are the playground's, one for
// each way of nesting the front end limits: each at the deepest the module takes, found in
// node, where the limits are the same, then checked in a Worker, the first while it is cold.
// Needs the module built (crates/spock_wasm/build.sh).
import assert from "node:assert/strict";
import { after, before, test } from "node:test";
import { createTestHarness } from "wrangler";
import { module } from "../../js/common.mjs";
import { check, initSync } from "../../pkg/spock.js";

initSync({ module });

const CONFIG = new URL("../wrangler.jsonc", import.meta.url).pathname;
const server = createTestHarness({ workers: [{ configPath: CONFIG }] });
before(() => server.listen());
after(() => server.close());

const range = (a, b) => Array.from({ length: b - a }, (_, i) => a + i);

/** A spec of two states, whose init, step and invariant are as given. */
const wrap = ({ pre = "", init = "0", next = "Self { x: 1 - self.x }", inv = "true" }) => `
fn f(x: Int) -> Int { x }
struct State { x: 0..=1 }
impl State {
    action init() -> State { ${pre}State { x: ${init} } }
    action next(self) -> State { ${next} }
    fn inv(self) -> Bool { ${inv} }
}
model m { init = State::init; next = State::next; invariants = [State::inv]; }
`;

/** Specs nesting `n` deep, by what nests. */
const SHAPES = {
  "ifs in an expression": (n) =>
    wrap({ init: `${"if true { ".repeat(n)}0${" } else { 0 }".repeat(n)}` }),
  calls: (n) => wrap({ init: `${"f(".repeat(n)}0${")".repeat(n)}` }),
  "anys in a step": (n) =>
    wrap({ next: `${"any { ".repeat(n)}Self { x: 1 - self.x }${" }".repeat(n)}` }),
  "a chain of ||": (n) =>
    wrap({ inv: range(0, n).map((i) => `self.x == ${i % 2}`).join(" || ") }),
  "a chain of +": (n) =>
    wrap({ next: `Self { x: (${range(0, n).map(() => "self.x").join(" + ")} + 1) % 2 }` }),
  requires: (n) => {
    const requires = range(0, n).map((i) => `require self.x != ${i + 2}; `);
    return wrap({ next: `${requires.join("")}Self { x: 1 - self.x }` });
  },
  "else-ifs of steps with lets": (n) =>
    wrap({
      next: `${range(0, n)
        .map((i) => `if self.x == ${i + 2} { let b${i} = ${i}; Self { x: b${i} % 2 } } else `)
        .join("")}{ Self { x: 1 - self.x } }`,
    }),
  "lets and requires after a choice": (n) =>
    wrap({
      pre: `let k = one_of(0..=1); let a0 = k; ${range(1, n)
        .map((i) => `let a${i} = a${i - 1}; require a${i} <= 1; `)
        .join("")}`,
      init: `a${n - 1}`,
    }),
};

const tooDeep = (outcome) => outcome.kind === "error" && /nested deeper/.test(outcome.message);

/** The largest `n` whose `make(n)` the module takes, if `1 < n < 1023`: then a probe took
 * `n` and one refused `n + 1`. How deep that is is the front end's choice, by its weights. */
function deepest(make) {
  let [ok, over] = [1, 1024];
  while (over - ok > 1) {
    const n = (ok + over) >> 1;
    if (tooDeep(check(make(n)).outcome)) over = n;
    else ok = n;
  }
  return ok;
}

test("the most deeply nested specs the module takes check in a Worker", async () => {
  for (const [shape, make] of Object.entries(SHAPES)) {
    const n = deepest(make);
    assert.ok(n > 1 && n < 1023, `${shape}: the module takes ${n}`);
    const response = await server.getWorker().fetch("/check", {
      method: "POST",
      body: JSON.stringify({ source: make(n) }),
    });
    const { report, thrown } = await response.json();
    assert.ok(report, `${shape} at ${n} threw ${JSON.stringify(thrown)}`);
    assert.equal(report.outcome.kind, "ok", `${shape} at ${n}: ${JSON.stringify(report.outcome)}`);
  }
});
