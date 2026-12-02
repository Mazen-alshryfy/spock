/**
 * The spock landing page: warm paper, Vulcan science teal, real `spock 0.8.0` sessions,
 * measured benchmarks, honest tool comparison, and Rust / TypeScript trace validation.
 */
import { esc } from './html.ts';
import { onboardPrompt } from './onboarding.ts';
import { capabilityTable, checkTable, proveTable } from './results.ts';
import { paint, SESSIONS } from './sessions.ts';

const AGENTS = ['pi', 'claude', 'codex', 'opencode'];

const INSTALLS = [
  { id: 'cargo', label: 'cargo', cmd: 'cargo install spock-cli' },
  { id: 'npm', label: 'npm', cmd: 'npx spock-cli check spec.spock' },
  {
    id: 'curl',
    label: 'curl',
    cmd: 'curl -fsSL https://spock.leostera.dev/install.sh | sh',
  },
];

const RUST_SNIPPET = `// Cargo.toml [dev-dependencies]: spock_trace = { version = "0.10", features = ["tracing"] }
#[test]
fn counter_matches_spec() {
    let collector = spock_trace::TracingCollector::new();
    collector.with_default(|| run_counter_scenario());
    spock_trace::assert_conforms(
        "specs/counter.spock",
        "two",
        &collector.finish(),
    );
}`;

const TS_SNIPPET = `// vitest + Cloudflare Workers / Durable Objects
import { createTrace } from "vitest-spock";
import "vitest-spock/node/setup";

test("coordinator matches specs/tcommit.spock", async () => {
  const trace = createTrace({ rm_state: { r1: "Working", r2: "Working", r3: "Working" } });
  await coordinator.prepare("r1", trace);
  await expect(trace).toConformTo("specs/tcommit.spock", { model: "three_rms" });
});`;

export function landing(): string {
  const marks = AGENTS.map(
    (agent) => `<img src="/logos/${agent}.svg" width="22" height="22" alt="">`,
  ).join('');
  const installTabs = INSTALLS.map(
    (item, i) =>
      `<button type="button" class="install-tab" data-install-cmd="${esc(item.cmd)}" aria-pressed="${i === 0}">${esc(item.label)}</button>`,
  ).join('');
  const tabs = SESSIONS.map(
    (session, i) =>
      `<button type="button" role="tab" id="tab-${session.id}" aria-controls="shot-${session.id}" aria-selected="${i === 0}" tabindex="${i === 0 ? 0 : -1}"><span class="n">${i + 1}</span><span><b>${esc(session.name)}</b> ${esc(session.caption)}</span></button>`,
  ).join('\n      ');
  const panels = SESSIONS.map(
    (session, i) => `<figure class="panel ${session.look}" role="tabpanel" id="shot-${session.id}" aria-labelledby="tab-${session.id}"${i === 0 ? '' : ' hidden'}>
        <div class="chrome" aria-hidden="true"><i></i><i></i><i></i><span>${esc(session.title)}</span></div>
        <pre>${paint(session.text, session.look)}</pre>
      </figure>`,
  ).join('\n      ');

  return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="theme-color" content="#fbf8f4" media="(prefers-color-scheme: light)">
<meta name="theme-color" content="#111517" media="(prefers-color-scheme: dark)">
<meta name="description" content="Spock is a modern, statically typed, natively compiled model checking and proof language: Rust-like syntax, TLA+ actions, Cranelift JIT, SMT inductive proofs, and Rust/TypeScript trace validation.">
<meta property="og:title" content="spock: statically typed, natively compiled model checking and proofs">
<meta property="og:description" content="Write concurrent and distributed specs once. Exhaustively model-check millions of states with Cranelift, prove invariants for all N with SMT, and validate real Rust & TypeScript traces.">
<link rel="icon" type="image/svg+xml" href="/spock.svg">
<link rel="stylesheet" href="/site.css">
<script src="/site.js" defer></script>
<title>spock: statically typed, natively compiled model checking and proofs</title>
</head>
<body>
<div class="page">
<header class="hero">
  <img class="mark" src="/spock.svg" width="88" height="88" alt="">
  <h1 id="title">spock</h1>
  <p class="tagline">a modern, statically typed, natively compiled model checking and proof language</p>
  <p class="description">Rust-like syntax meets TLA+’s logic of actions. Write one typed spec to exhaustively model-check millions of exact states with Cranelift, prove invariants for all <i>N</i> with EPR + Z3/cvc5, and check real Rust and TypeScript execution traces against your model.</p>
  <ul class="stats" aria-label="Highlights">
    <li><b>179/179</b><span>TLC oracle parity</span><small>0 differences across the corpus</small></li>
    <li><b>18.9M/s</b><span>compiled BFS</span><small>exact states via Cranelift JIT</small></li>
    <li><b>0.01 s</b><span>warm proofs</span><small>EPR + per-VC BLAKE3 cache</small></li>
  </ul>
  <div class="actions">
    <div class="onboard-action">
      <button class="onboard" type="button" data-copy="${esc(onboardPrompt)}" data-toast="Prompt copied: paste it into your agent">
        <span>Onboard your agent</span><span class="marks">${marks}</span>
      </button>
      <p class="copy-toast" role="status" hidden></p>
    </div>
    <div class="install" aria-label="Install spock">
      <div class="install-tabs" role="group" aria-label="Install method">${installTabs}</div>
      <div class="install-cmd-wrap">
        <code class="install-cmd">${esc(INSTALLS[0]!.cmd)}</code>
        <button type="button" class="install-copy" data-copy="${esc(INSTALLS[0]!.cmd)}" data-toast="Command copied">Copy</button>
        <p class="copy-toast" role="status" hidden></p>
      </div>
    </div>
    <p class="small"><a href="/book"><b>The Little Checker (interactive book)</b></a> · <a href="/typed-tla.pdf">Typed TLA paper</a> · <a href="/paper.pdf">Systems paper</a> · v0.10.0</p>
  </div>
</header>
<main>
  <section class="results shots" aria-labelledby="flow">
    <h2 id="flow">One spec, from model check to proof to production traces</h2>
    <p>Start with a typed state machine. Exhaustively explore finite instances in milliseconds to find shortest counterexamples, prove inductive invariants for all <i>N</i>, then validate traces emitted by your real tests.</p>
    <div class="turn">
      <div class="steps" role="tablist" aria-orientation="vertical" aria-label="Steps">
      ${tabs}
      </div>
      <div class="screen">
      ${panels}
      </div>
    </div>
  </section>

  <section class="results" aria-labelledby="speed-check">
    <h2 id="speed-check">Explicit-state model checking, compiled to native code</h2>
    <p><code>spock check</code> lowers your spec straight to Cranelift machine code and stores exact states (no lossy fingerprints), with parallel BFS, Tarjan SCC liveness under weak and strong fairness, symmetry reduction, and content-addressed caching.</p>
${checkTable()}
    <p class="note">Measured with <code>spock 0.8.0</code> (<code>--no-cache</code>) on an Apple M4 Pro (12 cores), 2026-12-02. All 179 models in the corpus match TLC’s exact distinct/generated state counts and verdicts.</p>
  </section>

  <section class="results" aria-labelledby="speed-prove">
    <h2 id="speed-prove">Automatic inductive proofs, cached per obligation</h2>
    <p><code>spock prove</code> splits initiation, consecution, safety, and evaluation well-definedness into independent verification conditions. Decidable EPR specs run directly in pure Rust; richer specs use warm non-incremental Z3 or cvc5 sessions with automatic 1D/2D total-map domain inference and per-VC BLAKE3 caching.</p>
${proveTable()}
    <p class="note">Measured with <code>spock 0.8.0</code> (Z3 5.4.1, Apple M4 Pro, 2026-12-02). Warm runs skip unchanged proved VCs without spawning a solver.</p>
  </section>

  <section class="results" aria-labelledby="traces">
    <h2 id="traces">Tie specs to real code</h2>
    <p>Specs rot when they live in a separate folder from the system they describe. Emit NDJSON traces from your existing Rust or TypeScript tests and check them against the exact same <code>.spock</code> file—zero production runtime dependency.</p>
    <div class="two-col">
      <div class="snippet">
        <h3>Rust · spock_trace</h3>
        <pre>${esc(RUST_SNIPPET)}</pre>
      </div>
      <div class="snippet">
        <h3>TypeScript · vitest-spock</h3>
        <pre>${esc(TS_SNIPPET)}</pre>
      </div>
    </div>
  </section>

  <section class="results" aria-labelledby="compare">
    <h2 id="compare">Where spock fits</h2>
    <p>Spock models the <b>protocol and state-machine layer</b> (Typed TLA: interleavings, crash/recovery, consensus, liveness, refinement). It complements—rather than replaces—code-level verifiers like Kani, CBMC, and Verus, which prove memory safety and low-level C/Rust code properties.</p>
${capabilityTable()}
  </section>
</main>
<footer>
  <p>made with &lt;3 by <a href="https://github.com/leostera">@leostera</a> at <a href="https://cloudflare.com">@cloudflare</a></p>
  <p class="links"><a href="/book">The Little Checker</a> · <a href="/typed-tla.pdf">Typed TLA (PDF)</a> · <a href="/paper.pdf">Systems paper (PDF)</a> · <a href="https://github.com/leostera/spock">GitHub</a> · <a href="https://crates.io/crates/spock-cli">crates.io</a> · <a href="https://www.npmjs.com/package/spock-cli">npm</a> · <a href="/llms.txt">llms.txt</a></p>
</footer>
</div>
</body>
</html>`;
}
