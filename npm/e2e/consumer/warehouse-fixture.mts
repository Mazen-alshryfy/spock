import { fileURLToPath } from "node:url";
import { Warehouse } from "./warehouse.mts";

export const projectRoot = fileURLToPath(new URL(".", import.meta.url));
export const spec = "specs/warehouse.spock";
export const model = "warehouse";
export const caseName = "cancelling returns the reserved unit";

export function observeCancellation() {
  const warehouse = new Warehouse({ dropCredit: process.env.E2E_DROP_CREDIT === "1" });
  const initial = { state: warehouse.snapshot() };
  warehouse.reserve();
  const reserved = { action: "reserve", state: warehouse.snapshot() };
  warehouse.cancel();
  const cancelled = { action: "cancel", state: warehouse.snapshot() };
  return [initial, reserved, cancelled];
}
