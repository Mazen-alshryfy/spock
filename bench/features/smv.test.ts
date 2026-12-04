import assert from "node:assert/strict";
import test from "node:test";
import { smvCases } from "./smv.ts";

const cases = smvCases();

test("each SMV workload has exactly one assertion and a unique runnable ID", () => {
  assert.equal(cases.length, 16);
  assert.equal(new Set(cases.map(({ id }) => id)).size, cases.length);
  for (const c of cases) {
    assert.match(c.id, /^[a-z0-9-]+$/);
    assert.equal(c.other.tool, "nusmv");
    if (c.other.tool !== "nusmv") throw new Error(`unexpected tool: ${c.id}`);
    assert.equal(c.other.smv.match(/^(?:CTL|LTL|INVAR)SPEC\b/gm)?.length, 1, c.id);
    assert.doesNotMatch(c.other.smv, /\b(?:JUSTICE|FAIRNESS|COMPASSION|process)\b/);
    assert.equal(c.spock.match(/^    (?:properties|invariants) = /gm)?.length, 1, c.id);
    assert.ok(c.spock.includes(`[State::${c.property}]`), c.id);
    assert.equal(c.spock.includes("expect ="), !c.expected, c.id);
    if (c.expected) assert.equal(c.fullStates, c.size + 1, c.id);
  }
});

test("every feature and scale has passing and failing controls", () => {
  for (const feature of ["branching", "within", "past", "words"]) {
    for (const size of [12, 256]) {
      const pair = cases.filter((c) => c.feature === feature && c.size === size);
      assert.deepEqual(pair.map((c) => c.expected), [true, false], `${feature}/${size}`);
      if (feature === "within") {
        for (const c of pair) {
          if (c.other.tool !== "nusmv") throw new Error(`unexpected tool: ${c.id}`);
          const deadline = size - Number(!c.expected);
          assert.match(c.other.smv, new RegExp(`^CTLSPEC ABF 0\\.\\.${deadline} \\(position = ${size}\\);$`, "m"));
          assert.ok(c.spock.includes(`within(${deadline}) { inevitably(State::goal) }`), c.id);
        }
      }
    }
  }
});
