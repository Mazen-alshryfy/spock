#!/usr/bin/env node
// Stages publishable npm packages from built `spock` binaries.
//
// Usage:
//   node npm/scripts/stage.mjs --target aarch64-apple-darwin --binary target/release/spock --out dist/npm
//   node npm/scripts/stage.mjs --main --out dist/npm
//   node npm/scripts/stage.mjs --version 0.6.0 --main --out dist/npm

import { chmodSync, copyFileSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const REPO_ROOT = resolve(dirname(fileURLToPath(import.meta.url)), "../..");

export const TARGETS = {
  "aarch64-apple-darwin": {
    pkg: "@leostera/spock-darwin-arm64",
    dir: "spock-darwin-arm64",
    os: ["darwin"],
    cpu: ["arm64"],
    bin: "spock",
  },
  "x86_64-apple-darwin": {
    pkg: "@leostera/spock-darwin-x64",
    dir: "spock-darwin-x64",
    os: ["darwin"],
    cpu: ["x64"],
    bin: "spock",
  },
  "x86_64-unknown-linux-musl": {
    pkg: "@leostera/spock-linux-x64",
    dir: "spock-linux-x64",
    os: ["linux"],
    cpu: ["x64"],
    bin: "spock",
  },
  "aarch64-unknown-linux-musl": {
    pkg: "@leostera/spock-linux-arm64",
    dir: "spock-linux-arm64",
    os: ["linux"],
    cpu: ["arm64"],
    bin: "spock",
  },
  "x86_64-pc-windows-msvc": {
    pkg: "@leostera/spock-win32-x64",
    dir: "spock-win32-x64",
    os: ["win32"],
    cpu: ["x64"],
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

function stagePlatform({ target, binary, out, version }) {
  const spec = TARGETS[target];
  if (!spec) {
    throw new Error(`Unknown target '${target}'. Expected one of: ${Object.keys(TARGETS).join(", ")}`);
  }

  const pkgDir = join(out, spec.dir);
  const binDir = join(pkgDir, "bin");
  mkdirSync(binDir, { recursive: true });

  const destBin = join(binDir, spec.bin);
  copyFileSync(binary, destBin);
  if (spec.os[0] !== "win32") {
    chmodSync(destBin, 0o755);
  }

  copyFileSync(join(REPO_ROOT, "LICENSE"), join(pkgDir, "LICENSE"));

  const pkgJson = {
    name: spec.pkg,
    version,
    description: `Prebuilt spock binary for ${spec.os[0]}-${spec.cpu[0]}`,
    license: "MIT",
    repository: {
      type: "git",
      url: "git+https://github.com/leostera/spock.git",
    },
    homepage: "https://github.com/leostera/spock",
    os: spec.os,
    cpu: spec.cpu,
    files: ["bin", "LICENSE"],
    publishConfig: {
      access: "public",
    },
  };
  writeFileSync(join(pkgDir, "package.json"), JSON.stringify(pkgJson, null, 2) + "\n");
  console.log(`staged ${spec.pkg}@${version} -> ${pkgDir}`);
}

function stageMain({ out, version }) {
  const srcDir = join(REPO_ROOT, "npm/spock-cli");
  const pkgDir = join(out, "spock-cli");
  const binDir = join(pkgDir, "bin");
  mkdirSync(binDir, { recursive: true });

  const pkgJson = JSON.parse(readFileSync(join(srcDir, "package.json"), "utf8"));
  pkgJson.version = version;
  pkgJson.optionalDependencies = Object.fromEntries(
    Object.values(TARGETS).map((t) => [t.pkg, version])
  );
  pkgJson.publishConfig = { access: "public" };

  writeFileSync(join(pkgDir, "package.json"), JSON.stringify(pkgJson, null, 2) + "\n");
  const destBin = join(binDir, "spock");
  copyFileSync(join(srcDir, "bin/spock"), destBin);
  chmodSync(destBin, 0o755);
  copyFileSync(join(srcDir, "README.md"), join(pkgDir, "README.md"));
  copyFileSync(join(REPO_ROOT, "LICENSE"), join(pkgDir, "LICENSE"));
  console.log(`staged spock-cli@${version} -> ${pkgDir}`);
}

const opts = parseArgs(process.argv.slice(2));
if (opts.main) {
  stageMain(opts);
} else {
  stagePlatform(opts);
}
