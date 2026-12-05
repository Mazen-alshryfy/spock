import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { existsSync, readFileSync } from "node:fs";
import test from "node:test";
import { pinActions } from "spock-cli/pin-actions.mjs";

const search = { spec: "specs/pin-actions.spock", model: "seek", invariant: "State::empty", maxDistinct: 20 };

test("pin action names and exact args once, not predicted states", () => {
  const file = "cases/discovered.json";
  pinActions(file, search);
  const original = readFileSync(file, "utf8");
  assert.deepEqual(JSON.parse(original), [{ action: "State::put", args: [2] }]);
  assert.throws(() => pinActions(file, { ...search, model: "at_init", invariant: "State::filled" }), { code: "EEXIST" });
  assert.equal(readFileSync(file, "utf8"), original);
});

test("a goal already true at Init needs no actions", () => {
  const file = "cases/init.json";
  pinActions(file, { ...search, model: "at_init", invariant: "State::filled" });
  assert.deepEqual(JSON.parse(readFileSync(file, "utf8")), []);
});

function pinCli(...args) {
  const p = spawnSync("./node_modules/.bin/spock-pin", args, { encoding: "utf8", timeout: 5000 });
  if (p.error) throw p.error;
  assert.equal(p.signal, null);
  return p;
}

test("pin a transition from the installed command, but not an unrelated exit 13", () => {
  const file = "cases/edge.json";
  const p = pinCli(search.spec, "--model", "seek_edge", "--step-property", "State::unchanged", "--out", file);
  assert.equal(p.status, 0, p.stderr);
  assert.deepEqual(JSON.parse(readFileSync(file)), [{ action: "State::put", args: [2] }]);

  const bad = "rejected-edge.json";
  const branchPrefix = pinCli(search.spec, "--model", "no_path", "--step-property", "State::reaches_negative", "--out", bad);
  assert.equal(branchPrefix.status, 1);
  assert.match(branchPrefix.stderr, /"kind":"property".*exit 13/);
  const ambiguous = pinCli(search.spec, "--model", "seek", "--step-property", "State::empty", "--invariant", "State::empty", "--out", bad);
  assert.equal(ambiguous.status, 1);
  assert.match(ambiguous.stderr, /exactly one/);
  assert.ok(!existsSync(bad));
});

test("no case from a different failure, a pass, a limit, unchecked obligations or rounded args", () => {
  for (const [changes, error] of [
    [{ invariant: "State::other" }, /expected invariant State::other.*State::empty/],
    [{ model: "plant" }, /"kind":"ok".*exit 0/],
    [{ maxDistinct: 1 }, /distinct states, limit 1/],
    [{ model: "distant", invariant: "State::not_four", maxDistinct: 1 }, /"kind":"error"/],
    [{ model: "unfinished" }, /unchecked.*State::eventually_filled/],
    [{ model: "wide_int" }, /not a safe JavaScript integer/],
  ]) {
    const file = "should-not-exist.json";
    assert.throws(() => pinActions(file, { ...search, ...changes }), error);
    assert.ok(!existsSync(file));
  }
});
