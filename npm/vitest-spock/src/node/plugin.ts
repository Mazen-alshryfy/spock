import { registerSpockMatchers, registerSpockTransport } from "../matcher.js";
import { createNodeTransport, type NodeRunnerOptions } from "./runner.js";

/**
 * Configure `vitest-spock` for a Node Vitest environment: registers the local `spock` CLI
 * transport and Vitest's `toConformTo` matcher.
 */
export function setupNodeSpock(options?: NodeRunnerOptions | undefined): void {
  const rootDir = options?.rootDir ?? process.env["VITEST_SPOCK_ROOT"] ?? process.cwd();
  const spockBin = options?.spockBin ?? process.env["SPOCK_BIN"];
  registerSpockTransport(
    createNodeTransport({
      rootDir,
      spockBin,
      onMissingBinary: options?.onMissingBinary,
      timeoutMs: options?.timeoutMs,
    }),
  );
  registerSpockMatchers();
}

export type SpockPluginOptions = NodeRunnerOptions;

/**
 * Minimal Vite/Vitest plugin for Node projects. Exports `VITEST_SPOCK_ROOT` (and `SPOCK_BIN`
 * when specified) and registers `vitest-spock/node/setup` in `test.setupFiles`.
 */
export function spock(options?: SpockPluginOptions | undefined): {
  name: string;
  config(): Record<string, unknown>;
} {
  return {
    name: "vitest-spock",
    config() {
      const env: Record<string, string> = {};
      if (options?.rootDir) env["VITEST_SPOCK_ROOT"] = options.rootDir;
      if (options?.spockBin) env["SPOCK_BIN"] = options.spockBin;
      return {
        test: {
          env,
          setupFiles: ["vitest-spock/node/setup"],
        },
      };
    },
  };
}
