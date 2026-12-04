import assert from "node:assert/strict";
import { expect, test } from "vitest";
import { createTrace } from "vitest-spock";
import { findSpockBinary } from "vitest-spock/node";
import { assertInstalledSpock } from "./installed-spock.mts";
import { caseName, model, observeCancellation, projectRoot, spec } from "./warehouse-fixture.mts";

test(caseName, async () => {
  assert.equal(process.env.SPOCK_BIN, undefined, "unset SPOCK_BIN to exercise package discovery");
  assertInstalledSpock(findSpockBinary({ rootDir: projectRoot }));

  const trace = createTrace();
  for (const line of observeCancellation()) trace.push(line);
  await expect(trace).toConformTo(spec, {
    model,
    timeoutMs: 3_000,
    requireAllActions: true,
    requireAllFields: true,
    maxStutters: 0,
  });
});
