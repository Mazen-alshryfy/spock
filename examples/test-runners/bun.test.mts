import { test } from "bun:test";
import { assertCancellation } from "./stock-ledger.mts";

test("returning the unit conforms", () => assertCancellation("return-unit"));
test("losing the unit diverges at cancellation", () => assertCancellation("lose-unit"));
