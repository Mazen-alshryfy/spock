/**
 * The spock.leostera.dev landing page: a white half with the pitch and the two ways in, and a
 * spock-teal half that prints the agent's loop on a real spec. Measured numbers and the Rust and
 * TypeScript trace hooks, one language at a time, follow below the fold.
 */
import { esc } from './html.ts';
import { onboardPrompt } from './onboarding.ts';
import { cpuTable, gpuTable, proveTable } from './results.ts';
import { GPU_RUN, paintCode, paintTerminal, STEPS } from './sessions.ts';

const VERSION = '0.11.0';
const AGENTS = ['pi', 'claude', 'codex', 'opencode'];

const INSTALLS = [
  { label: 'cargo', cmd: 'cargo install spock-cli' },
  { label: 'npm', cmd: 'npm install -D spock-cli' },
  { label: 'curl', cmd: 'curl -fsSL https://spock.leostera.dev/install.sh | sh' },
];

/** Trace hooks, one per language. Add a language by adding an entry. */
const HOOKS = [
  {
    id: 'rust',
    name: 'Rust',
    lib: 'spock_trace',
    from: 'tracing, log, OTel',
    code: `// Cargo.toml
// [dev-dependencies]
// spock_trace = { version = "0.11", features = ["tracing"] }

// The coordinator logs each step with plain tracing events:
tracing::info!(target: "spock", action = "prepare", arg = rm.name());

// cargo test checks the run against the spec when the guard drops:
const TCOMMIT: spock_trace::Spec<'static> =
    spock_trace::Spec::new("specs/tcommit.spock", Some("three_rms"));

#[test]
fn coordinator_follows_spec() {
    let _guard = TCOMMIT.expect_tracing();
    Coordinator::new(["r1", "r2", "r3"]).run();
}`,
  },
  {
    id: 'ts',
    name: 'TypeScript',
    lib: 'vitest-spock',
    from: 'Vitest, Node, Workers',
    code: `// npm install -D vitest-spock
import { expect, test } from "vitest";
import { createTrace } from "vitest-spock";

test("coordinator follows the spec", async () => {
  const trace = createTrace({
    rm_state: { r1: "Working", r2: "Working", r3: "Working" },
  });

  // The coordinator records each step it takes:
  const tx = new Coordinator(["r1", "r2", "r3"], {
    onStep: (action, args) => trace.step(action, args),
  });
  await tx.run();

  await expect(trace).toConformTo("specs/tcommit.spock", { model: "three_rms" });
});`,
  },
];

function hooks(): string {
  const tabs = HOOKS.map(
    (h, i) =>
      `<button type="button" role="tab" id="lang-${h.id}" aria-controls="hook-${h.id}" aria-selected="${i === 0}" tabindex="${i === 0 ? 0 : -1}"><span class="lang-name">${esc(h.name)}</span><span class="lang-meta"><code>${esc(h.lib)}</code> · ${esc(h.from)}</span></button>`,
  ).join('');
  const panels = HOOKS.map(
    (h, i) =>
      `<pre role="tabpanel" id="hook-${h.id}" aria-labelledby="lang-${h.id}" tabindex="0" data-active="${i === 0}">${paintCode(h.code)}</pre>`,
  ).join('\n      ');
  return `<div class="langs">
      <div class="lang-list" role="tablist" aria-orientation="vertical" aria-label="Language">${tabs}</div>
      <div class="hooks">
      ${panels}
      </div>
    </div>`;
}

function onboardButton(): string {
  const marks = AGENTS.map((a) => `<img src="/logos/${a}.svg" width="18" height="18" alt="">`).join('');
  return `<div class="copyable">
        <button class="onboard" type="button" data-copy="${esc(onboardPrompt)}" data-toast="Prompt copied. Paste it into your coding agent.">
          <span>Set up with your coding agent</span>
          <span class="marks" aria-hidden="true">${marks}</span>
        </button>
        <p class="toast" role="status" hidden></p>
      </div>`;
}

function install(): string {
  const tabs = INSTALLS.map(
    (it, i) =>
      `<button type="button" class="via" data-install-cmd="${esc(it.cmd)}" aria-pressed="${i === 0}">${esc(it.label)}</button>`,
  ).join('');
  return `<div class="install copyable">
        <code class="install-cmd">${esc(INSTALLS[0]!.cmd)}</code>
        <div class="install-via" role="group" aria-label="Install with">${tabs}</div>
        <button type="button" class="install-copy" data-copy="${esc(INSTALLS[0]!.cmd)}" data-toast="Copied.">Copy</button>
        <p class="toast" role="status" hidden></p>
      </div>`;
}

export function landing(): string {
  const tabs = STEPS.map(
    (s, i) =>
      `<button type="button" role="tab" id="tab-${s.id}" aria-controls="step-${s.id}" aria-selected="${i === 0}" tabindex="${i === 0 ? 0 : -1}"><kbd>${i + 1}</kbd>${esc(s.name)}<span class="mark ${s.result.kind}" title="${esc(s.result.label)}"><span class="sr">: ${esc(s.result.label)}</span></span></button>`,
  ).join('');
  const panels = STEPS.map(
    (s, i) =>
      `<section class="step" role="tabpanel" id="step-${s.id}" aria-labelledby="tab-${s.id}" data-active="${i === 0}">
          <p class="caption">${esc(s.caption)}</p>
          <pre tabindex="0">${paintTerminal(s.text)}</pre>
        </section>`,
  ).join('\n        ');

  return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="theme-color" content="#ffffff">
<meta name="description" content="Spock is a modern formal specification language. Its typed temporal logic improves on TLA+, and one spec is model checked, proved, and used to check your implementation.">
<meta property="og:title" content="spock: formal specification, end to end">
<meta property="og:description" content="A modern formal specification language with a typed temporal logic: exact-state model checking on CPU and GPU, SMT proofs, and trace checking for implementations.">
<link rel="icon" type="image/svg+xml" href="/spock.svg">
<link rel="preload" href="/fonts/bricolage.woff2" as="font" type="font/woff2" crossorigin>
<link rel="stylesheet" href="/site.css">
<script src="/site.js" defer></script>
<title>spock: formal specification, end to end</title>
</head>
<body>
<main>
  <div class="split">
    <section class="pitch" aria-labelledby="title">
      <header class="bar">
        <a class="brand" href="/" aria-label="spock home"><img src="/spock.svg" width="30" height="30" alt=""><span>spock</span></a>
        <nav aria-label="Primary">
          <a href="/book">Book</a>
          <a href="/paper.pdf">Paper</a>
          <a href="https://github.com/leostera/spock">GitHub</a>
          <a class="ver" href="https://github.com/leostera/spock/releases/tag/v${VERSION}">v${VERSION}</a>
        </nav>
      </header>

      <div class="thesis">
        <h1 id="title">Formal specification, end to end.</h1>
        <p class="lede">Spock’s typed temporal logic improves on TLA+: specs are type-checked before a single state is explored. The same spec is then model checked, proved, and used to check your implementation.</p>
        <dl class="sheet">
          <div><dt><code>spock check</code></dt><dd>Every reachable state, stored exactly. Native code through Cranelift, or the GPU with <code>--gpu</code>.</dd></div>
          <div><dt><code>spock prove</code></dt><dd>Inductive invariants for any N, through EPR, Z3, or cvc5. Counterexamples are triaged as reachable or not.</dd></div>
          <div><dt><code>spock trace</code></dt><dd>Recorded runs of Rust and TypeScript code, checked against the spec with action and field coverage.</dd></div>
        </dl>
        <div class="ways">
          ${onboardButton()}
          ${install()}
        </div>
      </div>

      <p class="proof">Verdicts and distinct-state counts match TLC on 176/176 models. Learn the language with <a href="/book">The Little Checker</a>.</p>
    </section>

    <section class="loop" aria-label="The agent loop on a real spec">
      <div class="tabs" role="tablist" aria-label="Loop steps">${tabs}</div>
      <div class="steps">
        ${panels}
      </div>
      <p class="source">Verbatim output from spock ${VERSION} on <code>specs/tcommit.spock</code>, a port of TLA+’s TCommit.</p>
    </section>
  </div>

  <section class="band" aria-labelledby="numbers">
    <div class="band-head">
      <h2 id="numbers">Exact-state model checking</h2>
      <p>Models compile to native code with Cranelift. States are stored whole rather than as hashes, so there are no fingerprint collisions. <code>--gpu</code> runs the same search on Apple Silicon through Metal or on NVIDIA GPUs through CUDA, and falls back to the CPU for anything it cannot lower.</p>
    </div>
    <pre class="run">${paintTerminal(GPU_RUN)}</pre>
    ${gpuTable()}
    <p class="note">warpspec stores 64-bit fingerprints; spock stores exact states. spock’s M4 Pro times are the best of several runs on an idle machine, and warpspec’s come from separate runs on the same M4 Pro, so the two columns are not a head-to-head result. The RTX 2080 Ti is a separate Linux machine. *TLC’s configuration also checks two temporal properties; the GPU runs check safety only.</p>
    <div class="pair">
      ${cpuTable()}
      ${proveTable()}
    </div>
    <p class="note">TLC parity: 176/176 models with the same verdict and distinct-state count. Every release also reruns 179/179 models against the previous baseline. Proofs use a built-in EPR prover first, then Z3 or cvc5, and cache each obligation by content.</p>
  </section>

  <section class="band code" aria-labelledby="traces">
    <div class="band-head">
      <h2 id="traces">Trace checking for implementations</h2>
      <p>Your tests record each step the implementation takes, and spock checks the run against the spec, with optional action and field coverage. The recording libraries are dev dependencies.</p>
    </div>
    ${hooks()}
  </section>

  <section class="close" aria-labelledby="start">
    <h2 id="start">Get started</h2>
    <div class="ways">
      ${onboardButton()}
      ${install()}
    </div>
  </section>
</main>

<footer class="foot">
  <a class="brand" href="/"><img src="/spock.svg" width="22" height="22" alt=""><span>spock</span></a>
  <nav aria-label="More">
    <a href="/book">The Little Checker</a>
    <a href="/paper.pdf">Systems paper</a>
    <a href="/typed-tla.pdf">Typed TLA paper</a>
    <a href="/llms.txt">llms.txt</a>
    <a href="https://crates.io/crates/spock-cli">crates.io</a>
    <a href="https://www.npmjs.com/package/spock-cli">npm</a>
    <a href="https://github.com/leostera/spock">GitHub</a>
  </nav>
  <p>MIT · v${VERSION}</p>
</footer>
</body>
</html>
`;
}
