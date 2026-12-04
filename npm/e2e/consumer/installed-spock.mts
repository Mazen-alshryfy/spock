import assert from "node:assert/strict";
import { realpathSync } from "node:fs";
import { isAbsolute, join, relative, sep } from "node:path";
import { projectRoot } from "./warehouse-fixture.mts";

export function assertInstalledSpock(binary: string | null): asserts binary is string {
  assert.ok(binary && isAbsolute(binary), "expected an absolute installed Spock binary path");
  // Resolve the root first: e.g. macOS can spell the same temp directory two ways.
  const vendor = join(realpathSync(projectRoot), "node_modules", "spock-cli", "vendor");
  const pathFromVendor = relative(vendor, realpathSync(binary));
  assert.ok(
    pathFromVendor && pathFromVendor !== ".." &&
      !pathFromVendor.startsWith(".." + sep) && !isAbsolute(pathFromVendor),
    `expected Spock from this project's spock-cli/vendor, got ${binary}`,
  );
}
