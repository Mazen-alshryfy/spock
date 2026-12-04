// A Durable Object that checks each of its steps against its spec before it keeps it, with
// spock's wasm module (src/index.js, RFD0011): the account takes the steps account.spock
// allows, refuses a withdrawal it can't cover, stays as it was, and goes on. Needs the module built
// (crates/spock_wasm/build.sh) and the native build (`cargo gc build --release -p spock-cli`,
// or SPOCK=path), which checks the trace the account keeps.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before, test } from "node:test";
import { createTestHarness } from "wrangler";

/** The repository, where the native build runs, with the spec paths as it takes them. */
const ROOT = new URL("../../../../", import.meta.url).pathname;
const SPOCK = process.env.SPOCK ?? join(ROOT, "target/release/spock");

const CONFIG = new URL("../wrangler.jsonc", import.meta.url).pathname;
const server = createTestHarness({ workers: [{ configPath: CONFIG }] });
before(() => server.listen());
after(() => server.close());

/** Takes the step `action(amount)` of the account `name`. */
async function take(name, action, amount) {
  const response = await server.getWorker().fetch(`/account/${name}/${action}`, {
    method: "POST",
    body: JSON.stringify({ amount }),
  });
  return response.json();
}

/** The account's balance and the trace it keeps. */
async function read(name) {
  return (await server.getWorker().fetch(`/account/${name}`)).json();
}

test("an account takes the steps its spec allows, and refuses one it doesn't", async () => {
  assert.deepEqual(await take("ada", "deposit", 50), { ok: true, balance: 50 });
  assert.deepEqual(await take("ada", "withdraw", 30), { ok: true, balance: 20 });
  const refused = await take("ada", "withdraw", 40);
  assert.equal(refused.ok, false);
  assert.equal(refused.balance, 20);
  // The step is the trace's fourth line, and the spec doesn't take it from the third's state.
  assert.equal(refused.report.outcome.kind, "diverges");
  assert.equal(refused.report.outcome.line, 4);
  assert.equal(refused.report.matched, 3);
  // The account is as it was, and takes the next step the spec allows.
  assert.deepEqual(await take("ada", "deposit", 5), { ok: true, balance: 25 });
  const { balance, lines } = await read("ada");
  assert.equal(balance, 25);
  assert.equal(lines.length, 4);
  // Another account is another Durable Object, with a trace of its own.
  const empty = await take("grace", "withdraw", 1);
  assert.equal(empty.ok, false);
  assert.equal(empty.report.outcome.line, 2);
  assert.deepEqual(await read("grace"), { balance: 0, lines: ['{"state":{"balance":0}}'] });
  // The native build reads the trace the account kept as a behavior of the spec too.
  const dir = mkdtempSync(join(tmpdir(), "spock-account-"));
  const file = join(dir, "ada.jsonl");
  writeFileSync(file, lines.join("\n") + "\n");
  const spec = new URL("../src/account.spock", import.meta.url).pathname;
  const printed = execFileSync(SPOCK, ["trace", spec, file, "--json"], { encoding: "utf8" });
  const report = JSON.parse(printed);
  assert.equal(report.outcome.kind, "matches");
  assert.equal(report.matched, 4);
});
