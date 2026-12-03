# spock-cli

Prebuilt native binaries for [`spock`](https://github.com/leostera/spock) — a modern, statically typed, natively compiled model checking and proof language.

## Install

```sh
bun add -D spock-cli
# or
npm install -D spock-cli
```

No `postinstall` scripts, no `trustedDependencies`, no platform subpackages, and no Rust toolchain required — all platform binaries are bundled directly in `spock-cli`.

## Usage

Run all `.spock` specs in your repo (discovered recursively, run in parallel, cached):

```sh
bun run spock
```

Or add a script to `package.json`:

```json
{
  "scripts": {
    "specs": "spock"
  }
}
```

Other commands:

```sh
bun run spock specs/                    # check all specs under specs/
bun run spock --filter shard            # filter models by substring
bun run spock check specs/foo.spock     # check one spec/model (Cranelift CPU)
bun run spock check --gpu specs/foo.spock # exact-state Metal / CUDA GPU BFS
bun run spock trace specs/foo.spock run.jsonl
bun run spock prove specs/foo.spock     # unbounded inductive proof via EPR + SMT
bun run spock skill                     # print coding-agent SKILL.md
```

## Platforms

- macOS arm64 (`darwin-arm64`)
- macOS x64 (`darwin-x64`)
- Linux x64 (`linux-x64`, static musl)
- Linux arm64 (`linux-arm64`, static musl)
- Windows x64 (`win32-x64`)
