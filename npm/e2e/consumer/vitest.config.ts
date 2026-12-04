import { defineConfig } from "vitest/config";
import { spock } from "vitest-spock/node";
import { projectRoot } from "./warehouse-fixture.mts";

export default defineConfig({
  root: projectRoot,
  plugins: [spock({ rootDir: projectRoot })],
  test: { include: ["warehouse.vitest.test.ts"] },
});
