# spock-cli

Prebuilt native binaries for [`spock`](https://github.com/leostera/spock), a statically typed TLA+ model checker in Rust.

## Install

```sh
bun add -D spock-cli
# or
npm install -D spock-cli
```

No `postinstall` scripts, no `trustedDependencies`, and no Rust toolchain required — platform binaries ship via `optionalDependencies`.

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
bun run spock check specs/foo.spock     # check one spec/model
bun run spock trace specs/foo.spock run.jsonl
bun run spock prove specs/foo.spock     # inductive proof via SMT
bun run spock skill                     # print coding-agent SKILL.md
```

## Platforms

- macOS arm64 (`@leostera/spock-darwin-arm64`)
- macOS x64 (`@leostera/spock-darwin-x64`)
- Linux x64 (`@leostera/spock-linux-x64`)
- Linux arm64 (`@leostera/spock-linux-arm64`)
- Windows x64 (`@leostera/spock-win32-x64`)
