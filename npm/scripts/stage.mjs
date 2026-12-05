#!/usr/bin/env node
// Stages the single bundled `spock-cli` npm package from built `spock` binaries.
//
// Usage:
//   node npm/scripts/stage.mjs --target aarch64-apple-darwin --binary target/release/spock --out dist/npm
//   node npm/scripts/stage.mjs --main --out dist/npm
//   node npm/scripts/stage.mjs --version 0.10.0 --main --out dist/npm

import { chmodSync, copyFileSync, existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const REPO_ROOT = resolve(dirname(fileURLToPath(import.meta.url)), "../..");

export const TARGETS = {
  "aarch64-apple-darwin": {
    vendorDir: "darwin-arm64",
    os: "darwin",
    bin: "spock",
  },
  "x86_64-apple-darwin": {
    vendorDir: "darwin-x64",
    os: "darwin",
    bin: "spock",
  },
  "x86_64-unknown-linux-musl": {
    vendorDir: "linux-x64",
    os: "linux",
    bin: "spock",
  },
  "aarch64-unknown-linux-musl": {
    vendorDir: "linux-arm64",
    os: "linux",
    bin: "spock",
  },
  "x86_64-pc-windows-msvc": {
    vendorDir: "win32-x64",
    os: "win32",
    bin: "spock.exe",
  },
};

function workspaceVersion() {
  const cargoToml = readFileSync(join(REPO_ROOT, "Cargo.toml"), "utf8");
  const match = cargoToml.match(/\[workspace\.package\][\s\S]*?^version\s*=\s*"([^"]+)"/m);
  if (!match) {
    throw new Error("Could not find [workspace.package] version in Cargo.toml");
  }
  return match[1];
}

function parseArgs(argv) {
  const opts = { main: false, target: null, binary: null, out: null, version: null };
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === "--main") opts.main = true;
    else if (arg === "--target") opts.target = argv[++i];
    else if (arg === "--binary") opts.binary = argv[++i];
    else if (arg === "--out") opts.out = argv[++i];
    else if (arg === "--version") opts.version = argv[++i];
    else throw new Error(`Unknown argument: ${arg}`);
  }
  if (!opts.out) throw new Error("--out DIR is required");
  if (!opts.main && (!opts.target || !opts.binary)) {
    throw new Error("Pass either --main or both --target and --binary");
  }
  opts.version = opts.version || workspaceVersion();
  return opts;
}

function stageTarget({ target, binary, out }) {
  const spec = TARGETS[target];
  if (!spec) {
    throw new Error(`Unknown target '${target}'. Expected one of: ${Object.keys(TARGETS).join(", ")}`);
  }

  const destDir = join(out, "spock-cli", "vendor", spec.vendorDir);
  mkdirSync(destDir, { recursive: true });

  const destBin = join(destDir, spec.bin);
  copyFileSync(binary, destBin);
  if (spec.os !== "win32") {
    chmodSync(destBin, 0o755);
  }
  console.log(`staged ${target} -> ${destBin}`);
}

function stageMain({ out, version }) {
  const srcDir = join(REPO_ROOT, "npm/spock-cli");
  const pkgDir = join(out, "spock-cli");
  const binDir = join(pkgDir, "bin");
  mkdirSync(binDir, { recursive: true });

  for (const [target, spec] of Object.entries(TARGETS)) {
    const destBin = join(pkgDir, "vendor", spec.vendorDir, spec.bin);
    if (!existsSync(destBin)) {
      throw new Error(`Missing staged binary for ${target} at ${destBin}`);
    }
    if (spec.os !== "win32") {
      chmodSync(destBin, 0o755);
    }
  }

  const pkgJson = JSON.parse(readFileSync(join(srcDir, "package.json"), "utf8"));
  pkgJson.version = version;
  delete pkgJson.optionalDependencies;

  writeFileSync(join(pkgDir, "package.json"), JSON.stringify(pkgJson, null, 2) + "\n");
  for (const file of Object.values(pkgJson.bin)) {
    copyFileSync(join(srcDir, file), join(pkgDir, file));
    chmodSync(join(pkgDir, file), 0o755);
  }
  for (const file of ["bin/bundled.cjs", "pin-actions.mjs", "pin-actions.d.mts", "README.md"]) {
    copyFileSync(join(srcDir, file), join(pkgDir, file));
  }
  copyFileSync(join(REPO_ROOT, "LICENSE"), join(pkgDir, "LICENSE"));

  console.log(`staged bundled spock-cli@${version} -> ${pkgDir}`);
}

const opts = parseArgs(process.argv.slice(2));
if (opts.main) {
  stageMain(opts);
} else {
  stageTarget(opts);
}
