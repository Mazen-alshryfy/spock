import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { join } from "node:path";
import { model, observeCancellation, projectRoot, spec } from "./warehouse-fixture.mts";

export function assertCancellationConforms() {
  assert.notEqual(process.platform, "win32", "this fixture uses the POSIX npm bin link");
  assert.equal(process.env.SPOCK_BIN, undefined, "unset SPOCK_BIN to exercise the installed CLI");
  const observations = observeCancellation();
  const child = spawnSync(
    join(projectRoot, "node_modules", ".bin", "spock"),
    ["trace", join(projectRoot, spec), "-", "--model", model, "--json", "--max-states", "100"],
    {
      input: observations.map(line => JSON.stringify(line)).join("\n") + "\n",
      encoding: "utf8",
      timeout: 3_000,
      killSignal: "SIGKILL",
      maxBuffer: 64 * 1024,
    },
  );
  if (child.error) throw child.error;
  assert.equal(child.signal, null, child.stderr);
  let report: unknown;
  try {
    report = JSON.parse(child.stdout);
  } catch (cause) {
    throw new Error(`spock trace did not return JSON (exit ${child.status}): ${child.stderr.trim()}`, { cause });
  }
  assert.ok(
    report && typeof report === "object" && "version" in report && report.version === 1 &&
      "model" in report && report.model === model &&
      "matched" in report && Number.isSafeInteger(report.matched) &&
      "states" in report && Number.isSafeInteger(report.states) &&
      "outcome" in report,
    `invalid spock trace report (exit ${child.status}): ${child.stderr || child.stdout}`,
  );
  const { outcome, matched, states } = report;
  assert.ok(outcome && typeof outcome === "object" && "kind" in outcome &&
    typeof outcome.kind === "string", "missing spock trace outcome");
  if (child.status !== 0 || outcome.kind !== "matches" ||
      matched !== observations.length || states !== observations.length) {
    const at = "line" in outcome && typeof outcome.line === "number" ? ` at line ${outcome.line}` : "";
    throw new Error(`spock trace: ${outcome.kind}${at} (matched ${matched}/${states}, exit ${child.status})\nspock outcome: ${JSON.stringify(outcome)}`);
  }
}
