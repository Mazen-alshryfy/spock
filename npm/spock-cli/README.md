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

## Save a model-selected regression input (next npm release)

When you want an implementation to exercise a particular behavior, keep the search separate from the model used to check the implementation. For example, a stream model can define `late_replay` as “after three publishes and completion, the late subscriber got the last two and then completion.” Only the search model adds `State::no_late_replay` (the negation of that goal) as an invariant. A counterexample to **that exact invariant** supplies the test inputs. An unrelated violation is not a test case.

Pin once from the project root. The command creates plain JSON; the test that consumes it can be Python, Go, TypeScript, or any other language:

```sh
./node_modules/.bin/spock-pin replay.spock --model seek_late_replay \
  --invariant State::no_late_replay --out cases/late-replay.json
```

For a goal about a *transition*, use `--step-property State::name` instead of `--invariant`. Only a matching step-property counterexample is accepted, not an arbitrary temporal failure with the same exit code. Or call the same helper in JavaScript:

```js
import { pinActions } from "spock-cli/pin-actions.mjs";

pinActions("cases/late-replay.json", {
  spec: "replay.spock", model: "seek_late_replay", invariant: "State::no_late_replay",
  maxDistinct: 160,
});
```

The file is a JSON array of `{ action, args }` in order, excluding Init. An empty array means the goal already held at Init; still check the application's initial state. This npm helper runs its own bundled native checker on one worker (defaults: 10,000 states, 10 seconds). A pass, a different violation, unchecked obligations, exceeded limits or an unsafe integer argument cannot create a case. An existing file is never replaced. Commit the inputs alongside the spec (including imports), the observation code and the dependency lockfile. **Replay the file; don't regenerate it in the test.**

For each replay, start a fresh implementation, capture its initial state, dispatch each action with its saved arguments, then snapshot the actual post-state immediately (including unchanged fields). Feed those observations to the local `spock trace` against the model *without* the search invariant. Never copy the checker's predicted states into the observation log. A finite match is not proof of liveness or of other executions.

## Platforms

- macOS arm64 (`darwin-arm64`)
- macOS x64 (`darwin-x64`)
- Linux x64 (`linux-x64`, static musl)
- Linux arm64 (`linux-arm64`, static musl)
- Windows x64 (`win32-x64`)
