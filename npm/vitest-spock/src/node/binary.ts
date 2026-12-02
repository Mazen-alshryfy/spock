import { execFileSync } from "node:child_process";
import { existsSync } from "node:fs";
import { createRequire } from "node:module";
import { homedir } from "node:os";
import { dirname, join, resolve } from "node:path";

export type FindBinaryOptions = Readonly<{
  /** Explicit path to the `spock` executable. */
  spockBin?: string | undefined;
  /** Starting directory when searching `node_modules/.bin/spock`. Defaults to `process.cwd()`. */
  rootDir?: string | undefined;
}>;

const PLATFORM_PACKAGES: Readonly<Record<string, string>> = {
  "darwin:arm64": "@leostera/spock-darwin-arm64/bin/spock",
  "darwin:x64": "@leostera/spock-darwin-x64/bin/spock",
  "linux:x64": "@leostera/spock-linux-x64/bin/spock",
  "linux:arm64": "@leostera/spock-linux-arm64/bin/spock",
  "win32:x64": "@leostera/spock-win32-x64/bin/spock.exe",
};

function canRun(bin: string): boolean {
  if ((bin.includes("/") || bin.includes("\\")) && !existsSync(bin)) {
    return false;
  }
  try {
    execFileSync(bin, ["--version"], { stdio: "pipe", timeout: 5_000 });
    return true;
  } catch {
    return false;
  }
}

function walkNodeModulesBins(startDir: string): string[] {
  const found: string[] = [];
  const exe = process.platform === "win32" ? "spock.cmd" : "spock";
  let cur = resolve(startDir);
  while (true) {
    found.push(join(cur, "node_modules", ".bin", exe));
    const parent = dirname(cur);
    if (parent === cur) break;
    cur = parent;
  }
  return found;
}

function resolvePlatformPackage(startDir: string): string | null {
  const target = PLATFORM_PACKAGES[`${process.platform}:${process.arch}`];
  if (target === undefined) return null;
  try {
    const req = createRequire(join(resolve(startDir), "package.json"));
    return req.resolve(target);
  } catch {
    return null;
  }
}

const binaryCache = new Map<string, string | null>();

/**
 * Locate the `spock` binary.
 *
 * Resolution order:
 * 1. `options.spockBin`
 * 2. `process.env.SPOCK_BIN`
 * 3. Installed `@leostera/spock-<platform>-<arch>` platform package (via `spock-cli`)
 * 4. Nearest `node_modules/.bin/spock` walking up from `options.rootDir` / `process.cwd()`
 * 5. `~/.cargo/bin/spock`
 * 6. `spock` on `PATH`
 */
export function findSpockBinary(options?: FindBinaryOptions | undefined): string | null {
  const startDir = options?.rootDir ?? process.cwd();
  const cacheKey = `${options?.spockBin ?? ""}\0${process.env["SPOCK_BIN"] ?? ""}\0${startDir}`;
  if (binaryCache.has(cacheKey)) {
    return binaryCache.get(cacheKey) ?? null;
  }

  const candidates: string[] = [];
  if (options?.spockBin) candidates.push(options.spockBin);
  if (process.env["SPOCK_BIN"]) candidates.push(process.env["SPOCK_BIN"]);
  const platformPkg = resolvePlatformPackage(startDir);
  if (platformPkg) candidates.push(platformPkg);
  candidates.push(...walkNodeModulesBins(startDir));
  candidates.push(resolve(homedir(), ".cargo", "bin", process.platform === "win32" ? "spock.exe" : "spock"));
  candidates.push("spock");

  let resolved: string | null = null;
  for (const candidate of candidates) {
    if (canRun(candidate)) {
      resolved = candidate;
      break;
    }
  }
  binaryCache.set(cacheKey, resolved);
  return resolved;
}

/** Clear the cached binary resolution result (primarily for tests). */
export function resetSpockBinaryCache(): void {
  binaryCache.clear();
}
