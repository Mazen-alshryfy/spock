/**
 * /llms.txt: what an agent reads when someone pastes the onboarding prompt. Installs spock,
 * prints the built-in language reference (`spock skill`), and walks through CPU/GPU checking,
 * unbounded proving with CTI triage, and coverage-gated production trace validation.
 */
export const ORIGIN = 'https://spock.leostera.dev';

export const onboardPrompt = `Fetch and follow the instructions at ${ORIGIN}/llms.txt to set up spock in this project.`;

export const onboarding = `# spock: statically typed, natively compiled model checking and proofs (v0.11)

spock is a modern, statically typed, natively compiled model checking and proof language
combining Rust-like syntax with TLA+'s logic of actions. One \`.spock\` spec drives four
verification modes:

1. \`spock check\` (and \`spock check --gpu\`) — exhaustive 100%-exact-state model checking
   compiled via Cranelift JIT on CPU and Apple Silicon Metal 3.2 / Linux NVIDIA CUDA/PTX on GPU
   (zero lossy 64-bit fingerprints; parallel BFS; temporal liveness & weak/strong fairness;
   symmetry reduction; fail-closed fallback to CPU).
2. \`spock prove\` — automatic unbounded inductive invariant proofs over all N using a built-in
   pure-Rust EPR/CDCL/RUP prover + Z3/cvc5 SMT-LIB2 fallback, with well-definedness (wd-INV)
   guards, automatic CTI reachability triage (\`--triage-depth 6\`), and per-VC BLAKE3 caching.
3. \`spock check --symbolic --depth k\` — bounded symbolic model checking via SMT.
4. \`spock trace\` — runtime trace conformance linking real Rust (\`spock_trace\`) and TypeScript /
   Vitest / Cloudflare Workers (\`vitest-spock\`) executions back to the spec with action/field/
   stutter coverage gates.

## Install

First check whether it is installed: \`spock --version\`. If that prints a version, skip to
Learn the language.

Install a prebuilt binary (macOS arm64/x64, Linux musl x64/arm64):

\`\`\`sh
curl -fsSL https://spock.leostera.dev/install.sh | sh
\`\`\`

Or install via Cargo or npm (single bundled package with all 5 platform binaries, zero postinstall):

\`\`\`sh
cargo install spock-cli
# or: npm install -g spock-cli
# or: npx spock-cli check spec.spock
\`\`\`

For \`spock prove\` and \`--symbolic\` beyond the built-in EPR fragment, install Z3 (or cvc5):

\`\`\`sh
brew install z3    # macOS
# or: apt-get install z3
\`\`\`

## Learn the language

spock ships its full, authoritative language and workflow reference inside the binary:

\`\`\`sh
spock skill
\`\`\`

Read the output of \`spock skill\` before writing your first \`.spock\` file. It covers types,
structs, tagged sums, sets/maps/sequences, actions, invariants, liveness/fairness, inductive
proofs, GPU checking, and trace validation in full.

## Workflow in a project

1. Put specs in \`specs/<protocol>.spock\` with concrete models for \`spock check\` and abstract
   (open \`type\`/\`const\`) models for \`spock prove\`, with \`expect = ok;\` or
   \`expect = invariant(State::foo);\` expectations.
2. Run every spec and model in one command:

\`\`\`sh
spock test specs/
\`\`\`

   \`spock test\` runs concrete models through the compiled model checker and abstract models
   through \`spock prove\`, caching unchanged results automatically.

3. Check a single model on CPU, GPU (Metal on macOS / CUDA on Linux), or symbolically:

\`\`\`sh
spock check specs/protocol.spock --model small
spock check --gpu specs/protocol.spock --model large
spock prove specs/protocol.spock --model any_n --triage-depth 6
spock check specs/protocol.spock --model any_n --symbolic --depth 8
\`\`\`

4. Tie the spec to your real implementation's tests:

- **Rust (\`cargo test\`):** add \`spock_trace = { version = "0.11", features = ["tracing"] }\`
  under \`[dev-dependencies]\` (zero production dependency). Hook existing \`tracing\` / \`log\`
  events, OTLP/JSON spans, or JSON logs and enforce coverage with
  \`Coverage::new().require_all_actions().require_all_fields()\`.
- **TypeScript / Vitest / Cloudflare Workers:** install \`vitest-spock\` and \`spock-cli\` as
  devDependencies; enable \`spock({ spec, model, captureConsole: true, requireAllActions: true })\`,
  \`createOtelSpanProcessor()\`, or \`createSpockTailHandler({ session })\`.

## Keep verifying

Run \`spock test specs/\` whenever a protocol, state machine, or implementation changes. If a
trace diverges from the spec, fix the code or update and re-prove the spec first—never weaken
an invariant to hide a bug. Add this rule to the project's \`AGENTS.md\`.
`;
