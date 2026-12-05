import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { after, before, test } from "node:test";
import { createTestHarness } from "wrangler";

const configPath = new URL("../wrangler.jsonc", import.meta.url).pathname;
const server = createTestHarness({ workers: [{ configPath }] });
before(() => server.listen());
after(() => server.close());

function post(path, body) {
  return server.getWorker().fetch(path, {
    method: "POST",
    headers: { "content-type": "application/json" },
    body,
  });
}

test("routes that expect JSON return a JSON 400 for missing or invalid bodies", async () => {
  for (const path of ["/check", "/trace", "/account/body-test/deposit"]) {
    for (const body of [undefined, "", "not JSON"]) {
      const response = await post(path, body);
      assert.equal(response.status, 400, path);
      assert.match(response.headers.get("content-type"), /^application\/json\b/);
      assert.deepEqual(await response.json(), { error: "Expected a valid JSON request body" });
    }
    const response = await post(path, "null");
    assert.equal(response.status, 400, path);
    assert.deepEqual(await response.json(), { error: "Expected a JSON object as the request body" });
  }

  const account = await server.getWorker().fetch("/account/body-test");
  assert.equal(account.status, 200);
  assert.deepEqual(await account.json(), { balance: 0, lines: ['{"state":{"balance":0}}'] });
  const deposit = await post("/account/body-test/deposit", JSON.stringify({ amount: 1 }));
  assert.equal(deposit.status, 200);
  assert.deepEqual(await deposit.json(), { ok: true, balance: 1 });
});

test("valid envelopes retain the checker reports and errors", async () => {
  const source = readFileSync(new URL("../src/account.spock", import.meta.url), "utf8");
  const trace = '{"state":{"balance":0}}\n{"action":"deposit","args":[1],"state":{"balance":1}}\n';
  const checked = await post("/check", JSON.stringify({ source }));
  assert.equal(checked.status, 200);
  assert.equal((await checked.json()).report.outcome.kind, "ok");
  const traced = await post("/trace", JSON.stringify({ source, trace }));
  assert.equal(traced.status, 200);
  assert.equal((await traced.json()).report.outcome.kind, "matches");
  const refused = await post("/check", JSON.stringify({ source, options: { maxStates: 10 } }));
  assert.equal(refused.status, 200);
  const { thrown } = await refused.json();
  assert.equal(thrown?.name, "SpockError");
  assert.match(thrown.message, /unknown field `maxStates`/);
});

test("an unknown route does not try to read a JSON body", async () => {
  assert.equal((await post("/unknown", undefined)).status, 404);
});
