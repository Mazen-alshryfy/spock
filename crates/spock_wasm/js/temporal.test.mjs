import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { check, initSync } from "../pkg/spock.js";
import { module } from "./common.mjs";

initSync({ module });

const source = (name) =>
  readFileSync(new URL(`../../../specs/${name}.spock`, import.meta.url), "utf8");

test("the VM checks branching, change bounds and past-time histories in wasm", () => {
  const recovery = source("recovery_choices");
  assert.equal(check(recovery, { model: "recoverable" }).outcome.kind, "ok");
  const missingExit = check(recovery, { model: "no_rollback" });
  assert.equal(missingExit.outcome.name, "State::both_exits");
  assert.equal(missingExit.trace_kind, "branching_prefix");
  const orders = source("shipping_history");
  assert.equal(check(orders, { model: "signed_orders" }).outcome.kind, "ok");
  const missingSignoff = check(orders, { model: "missing_signoff" });
  assert.equal(missingSignoff.outcome.kind, "property");
  assert.equal(missingSignoff.outcome.name, "State::signed_before_shipping");
  assert.equal(missingSignoff.trace.length, 3);
});

test("a random retry is not a scheduler choice to idle", () => {
  const retry = source("retrying_delivery");
  assert.equal(check(retry, { model: "retry" }).outcome.kind, "ok");
  const report = check(retry, { model: "may_park" });
  assert.equal(report.outcome.name, "State::has_a_chance");
  assert.equal(report.trace_kind, "probability_initial");
});
