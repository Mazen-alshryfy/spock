import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

type Cancellation = "return-unit" | "lose-unit";

class Warehouse {
  #free = 2;
  #held = 0;

  reserve() {
    this.#free--;
    this.#held++;
  }

  cancel(cancellation: Cancellation) {
    this.#held--;
    if (cancellation === "return-unit") this.#free++;
  }

  snapshot() {
    return { free: this.#free, held: this.#held };
  }
}

export function assertCancellation(cancellation: Cancellation) {
  const warehouse = new Warehouse();
  const initial = { state: warehouse.snapshot() };
  warehouse.reserve();
  const reserved = { action: "reserve", state: warehouse.snapshot() };
  warehouse.cancel(cancellation);
  const cancelled = { action: "cancel", state: warehouse.snapshot() };
  const input = [initial, reserved, cancelled].map(line => JSON.stringify(line)).join("\n") + "\n";

  // Always compare with the correct model, even when the implementation loses a unit.
  const spec = fileURLToPath(new URL("../stock_ledger.spock", import.meta.url));
  const child = spawnSync(
    process.env.SPOCK_BIN || "spock",
    ["trace", spec, "-", "--model", "conserved", "--json", "--max-states", "100"],
    { input, encoding: "utf8", shell: false, timeout: 2_000, killSignal: "SIGKILL", maxBuffer: 64 * 1024 },
  );
  assert.ifError(child.error);
  assert.equal(child.signal, null);

  const losesUnit = cancellation === "lose-unit";
  assert.equal(child.status, losesUnit ? 14 : 0, child.stderr || child.stdout);
  const report: unknown = JSON.parse(child.stdout);
  assert.ok(report && typeof report === "object" && "outcome" in report);
  const { outcome } = report;
  assert.ok(outcome && typeof outcome === "object" && "kind" in outcome);
  assert.equal("version" in report && report.version, 1);
  assert.equal("model" in report && report.model, "conserved");
  assert.equal("states" in report && report.states, 3);
  assert.equal("matched" in report && report.matched, losesUnit ? 2 : 3);
  assert.equal(outcome.kind, losesUnit ? "diverges" : "matches");
  if (losesUnit) assert.equal("line" in outcome && outcome.line, 3);
}
