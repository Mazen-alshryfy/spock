/**
 * The spock.leostera.dev landing page (v0.11.0): Abyssal Command Plot aesthetic —
 * deep slate-teal canvas, Vulcan science cyan, keyboard-first 4-stage verification workbench,
 * measured exact-state GPU & CPU benchmarks, inductive proofs, and Rust/TypeScript traces.
 */
import { esc } from './html.ts';
import { onboardPrompt } from './onboarding.ts';
import { capabilityTable, cpuTable, gpuTable, proveTable } from './results.ts';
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

const RUST_SNIPPET = `// Cargo.toml [dev-dependencies] — zero production dependencies:
// spock_trace = { version = "0.11", features = ["tracing"] }
#[test]
fn coordinator_matches_spec() {
    let collector = spock_trace::TracingCollector::new();
    collector.with_default(|| run_two_phase_commit());
    spock_trace::assert_conforms_with(
        "specs/tcommit.spock",
        "three_rms",
        &collector.finish(),
        spock_trace::Coverage::new()
            .require_all_actions()
            .require_all_fields(),
    );
}`;

const TS_SNIPPET = `// Vitest + Cloudflare Workers / Durable Objects / Tail Workers
import { createTrace } from "vitest-spock";
import "vitest-spock/node/setup";

test("coordinator matches specs/tcommit.spock", async () => {
  const trace = createTrace({
    rm_state: { r1: "Working", r2: "Working", r3: "Working" },
  });
  await coordinator.prepare("r1", trace);
  await expect(trace).toConformTo("specs/tcommit.spock", {
    model: "three_rms",
    requireAllActions: true,
    requireAllFields: true,
  });
});`;

export function landing(): string {
  const marks = AGENTS.map(
    (agent) => `<img src="/logos/${agent}.svg" width="20" height="20" alt="">`,
  ).join('');
  const installTabs = INSTALLS.map(
    (item, i) =>
      `<button type="button" class="install-tab" data-install-cmd="${esc(item.cmd)}" aria-pressed="${i === 0}">${esc(item.label)}</button>`,
  ).join('');
  const stageButtons = SESSIONS.map(
    (session, i) =>
      `<button type="button" class="stage" role="tab" id="tab-${session.id}" aria-controls="shot-${session.id}" aria-selected="${i === 0}" tabindex="${i === 0 ? 0 : -1}" data-key="${i + 1}">
        <div class="stage-head">
          <span class="stage-step">${esc(session.step)}</span>
          <span class="stage-tag tag-${session.tagKind}">${esc(session.tag)}</span>
        </div>
        <h3>${esc(session.name)}</h3>
        <p>${esc(session.caption)}</p>
      </button>`,
  ).join('\n      ');
  const stagePanels = SESSIONS.map(
    (session, i) =>
      `<figure class="panel ${session.look}" role="tabpanel" id="shot-${session.id}" aria-labelledby="tab-${session.id}"${i === 0 ? '' : ' hidden'}>
        <div class="chrome">
          <span class="chrome-title">${esc(session.title)}</span>
          <span class="chrome-meta">${esc(session.meta)}</span>
        </div>
        <pre>${paint(session.text, session.look)}</pre>
      </figure>`,
  ).join('\n      ');

  return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="theme-color" content="#071419">
<meta name="description" content="Spock is a modern, statically typed, natively compiled model checking and proof language: Rust-like syntax, TLA+ actions, Cranelift CPU + exact-state Metal/CUDA GPU BFS, SMT inductive proofs, and Rust/TypeScript trace validation.">
<meta property="og:title" content="spock: statically typed, natively compiled model checking and proofs">
<meta property="og:description" content="Write one typed spec. Check hundreds of millions of exact states on CPU or Metal/CUDA GPU, prove invariants for all N with EPR + Z3/cvc5, and validate real Rust & TypeScript traces.">
<link rel="icon" type="image/svg+xml" href="/spock.svg">
<link rel="stylesheet" href="/site.css">
<script src="/site.js" defer></script>
<title>spock: statically typed, natively compiled model checking and proofs</title>
</head>
<body>
<div class="shell">
  <header class="topbar">
    <a class="brand" href="/">
      <img class="brand-mark" src="/spock.svg" width="28" height="28" alt="">
      <span class="brand-name">spock</span>
      <span class="brand-ver">v0.11.0</span>
    </a>
    <nav class="topnav" aria-label="Primary">
      <a href="/book">The Little Checker</a>
      <a href="#workbench">Workflow</a>
      <a href="#gpu">GPU</a>
      <a href="#benchmarks">Benchmarks</a>
      <a href="#traces">Traces</a>
      <a href="#papers">Papers</a>
      <a href="https://github.com/leostera/spock">GitHub</a>
    </nav>
  </header>

  <section class="hero">
    <div class="hero-copy">
      <p class="eyebrow">TYPED TEMPORAL LOGIC OF ACTIONS · CPU + METAL + CUDA + SMT</p>
      <h1 id="title">spock</h1>
      <p class="headline">Write the spec once. Check on GPU, prove for all <i>N</i>, verify production traces.</p>
      <p class="lede">Rust-like syntax meets TLA+’s logic of actions. Exhaustively model-check hundreds of millions of <strong>100% exact states</strong> with Cranelift, Apple Metal 3.2, and Linux NVIDIA CUDA/PTX—zero lossy fingerprints—prove inductive invariants with built-in EPR + Z3/cvc5, and enforce conformance on real Rust and TypeScript tests.</p>
      <dl class="ledger" aria-label="Measured highlights">
        <div>
          <dt>TLC Oracle Parity</dt>
          <dd>179/179</dd>
          <span>0 differences across corpus</span>
        </div>
        <div>
          <dt>Exact GPU Search</dt>
          <dd>353M/s</dd>
          <span>EWD998 N=4 · 0.70 s CUDA</span>
        </div>
        <div>
          <dt>Unbounded Proofs</dt>
          <dd>0.00–0.49 s</dd>
          <span>EPR + Z3/cvc5 · 0.03 s warm</span>
        </div>
        <div>
          <dt>Lean 4 Proof</dt>
          <dd>2,745 LOC</dd>
          <span>0 sorry · 0 custom axioms</span>
        </div>
      </dl>
    </div>

    <aside class="hero-panel" aria-label="Get started">
      <div class="panel-label">QUICKSTART · AGENT OR CLI</div>
      <div class="onboard-box">
        <button class="onboard" type="button" data-copy="${esc(onboardPrompt)}" data-toast="Prompt copied — paste into your coding agent">
          <span class="onboard-text">
            <strong>Onboard your coding agent</strong>
            <small>Copies the <code>/llms.txt</code> setup prompt</small>
          </span>
          <span class="marks">${marks}</span>
        </button>
        <p class="copy-toast" role="status" hidden></p>
      </div>

      <div class="install" aria-label="Install spock">
        <div class="install-head">
          <div class="install-tabs" role="group" aria-label="Install method">${installTabs}</div>
          <span class="install-hint">macOS · Linux · Windows</span>
        </div>
        <div class="install-cmd-wrap">
          <code class="install-cmd">${esc(INSTALLS[0]!.cmd)}</code>
          <button type="button" class="install-copy" data-copy="${esc(INSTALLS[0]!.cmd)}" data-toast="Install command copied">Copy</button>
          <p class="copy-toast" role="status" hidden></p>
        </div>
      </div>

      <div class="doc-grid">
        <a class="doc-card doc-featured" href="/book">
          <strong>The Little Checker</strong>
          <span>Interactive web book — learn Typed TLA step by step →</span>
        </a>
        <a class="doc-card" href="/paper.pdf">
          <strong>Systems paper (PDF)</strong>
          <span>Compiler, GPU tiers, EPR/SMT, traces</span>
        </a>
        <a class="doc-card" href="/typed-tla.pdf">
          <strong>Typed TLA paper (PDF)</strong>
          <span>Semantics &amp; Lean 4 mechanization</span>
        </a>
      </div>
    </aside>
  </section>

  <main>
    <section class="band" id="workbench" aria-labelledby="workbench-h">
      <div class="band-head">
        <div>
          <p class="kicker">VERIFIED HILL-CLIMBING LOOP · PRESS 1–4 OR ← / →</p>
          <h2 id="workbench-h">Review a 40-line spec, not 10,000 lines of distributed code</h2>
        </div>
        <p class="band-desc">One <code>.spock</code> file drives finite-state model checking, unbounded proofs with reachable counterexample triage, and coverage-gated production trace conformance.</p>
      </div>
      <div class="workbench">
        <div class="loop-rail" role="tablist" aria-label="Verification workflow stages">
          ${stageButtons}
        </div>
        <div class="screen">
          ${stagePanels}
        </div>
      </div>
    </section>

    <section class="band" id="gpu" aria-labelledby="gpu-h">
      <div class="band-head">
        <div>
          <p class="kicker">EXACT-STATE GPU MODEL CHECKING · RFD0010</p>
          <h2 id="gpu-h">Hundreds of millions of states, zero lossy fingerprints</h2>
        </div>
        <p class="band-desc">Static types let <code>spock check --gpu</code> bit-pack states directly into flat GPU memory and JIT-compile specialized kernels for Apple Silicon Metal 3.2 and zero-SDK Linux NVIDIA CUDA/PTX—automatically failing closed to CPU on unsupported constructs or hardware limits.</p>
      </div>
      <div class="tier-grid">
        <article class="tier-card">
          <div class="tier-top"><code>QUOT32</code><span>≤ 52 bits</span></div>
          <h3>4-byte bijective quotienting</h3>
          <p>Exact 64-bit Feistel permutation splits each state into partition, slot, and packed quotient+displacement—248M exact states of <code>EWD998 N=4</code> in <strong>0.70 s</strong> on RTX 2080 Ti CUDA and <strong>1.33 s</strong> on M4 Pro Metal.</p>
        </article>
        <article class="tier-card">
          <div class="tier-top"><code>INLINE62 / 63</code><span>53–63 bits</span></div>
          <h3>8-byte exact inline hash table</h3>
          <p>Full 62/63-bit states live directly inside cache-partitioned open-addressed slots with hard-capped probe loops and fail-closed overflow detection—zero indirection and zero hash collisions.</p>
        </article>
        <article class="tier-card">
          <div class="tier-top"><code>SLAB</code><span>&gt; 63 bits</span></div>
          <h3>Hybrid flat + 2,048-partition exact slab</h3>
          <p>Small/medium models run in a zero-scatter flat table with 8-bit <code>h2</code> tags and warp/SIMD coalesced emission (<code>PaxosCommit</code> 6-word exact states in <strong>22.4 ms</strong> CUDA / <strong>45 ms</strong> Metal), handing off seamlessly to 2,048 SLC-resident partitions for 561.7M-state models like <code>LamportMutex N=4</code>.</p>
        </article>
      </div>
    </section>

    <section class="band" id="benchmarks" aria-labelledby="bench-h">
      <div class="band-head">
        <div>
          <p class="kicker">MEASURED PERFORMANCE · V0.11.0</p>
          <h2 id="bench-h">Exact states at GPU speed, Cranelift CPU speed, and sub-second proofs</h2>
        </div>
        <p class="band-desc">Every row is exact-state checked (zero 64-bit fingerprint risk) on Apple M4 Pro (12-core CPU, 16-core Metal 4 GPU, 48 GiB) and Linux NVIDIA RTX 2080 Ti (68 SMs, 11 GiB GDDR6, <code>libcuda.so.1</code> + <code>clang++</code> PTX disk cache).</p>
      </div>

      <div class="bench-block">
        <div class="subhead">
          <h3>Exact-state GPU model checking (Metal 3.2 &amp; CUDA/PTX)</h3>
          <span>vs. TLC (12w) and warpspec Metal (lossy fp64)</span>
        </div>
        ${gpuTable()}
      </div>

      <div class="bench-split">
        <div class="bench-block">
          <div class="subhead">
            <h3>12-worker CPU model checking</h3>
            <span>Cranelift JIT vs. TLC &amp; everystate</span>
          </div>
          ${cpuTable()}
        </div>
        <div class="bench-block">
          <div class="subhead">
            <h3>Unbounded inductive proofs</h3>
            <span>EPR + Z3/cvc5 + BLAKE3 cache</span>
          </div>
          ${proveTable()}
        </div>
      </div>
    </section>

    <section class="band" id="traces" aria-labelledby="traces-h">
      <div class="band-head">
        <div>
          <p class="kicker">SPEC ↔ CODE CONFORMANCE · ZERO PROD DEPENDENCIES</p>
          <h2 id="traces-h">Tie your real Rust and TypeScript tests directly to the spec</h2>
        </div>
        <p class="band-desc">Hook existing <code>tracing</code>, <code>log</code>, OTLP spans, <code>console</code> logs, or Cloudflare Tail Workers. Coverage gates (<code>--require-all-actions</code>, <code>--require-all-fields</code>, <code>--max-stutters</code>) and strict value decoding stop tests from passing on vacuous traces.</p>
      </div>
      <div class="code-split">
        <figure class="panel editor">
          <div class="chrome">
            <span class="chrome-title">Rust · spock_trace (cargo test)</span>
            <span class="chrome-meta">[dev-dependencies] only</span>
          </div>
          <pre>${paint(RUST_SNIPPET, 'editor')}</pre>
        </figure>
        <figure class="panel editor">
          <div class="chrome">
            <span class="chrome-title">TypeScript · vitest-spock (Node &amp; Cloudflare Workers)</span>
            <span class="chrome-meta">Vitest matcher + Tail Worker adapter</span>
          </div>
          <pre>${paint(TS_SNIPPET, 'editor')}</pre>
        </figure>
      </div>
    </section>

    <section class="band" id="compare" aria-labelledby="compare-h">
      <div class="band-head">
        <div>
          <p class="kicker">HONEST TRADE-OFFS</p>
          <h2 id="compare-h">How spock compares to TLC, WarpSpec, Apalache, Quint, and code verifiers</h2>
        </div>
        <p class="band-desc">Use spock for protocols, state machines, and distributed designs. Pair it with Kani, Verus, or CBMC when verifying unsafe Rust pointers or C memory layout.</p>
      </div>
      ${capabilityTable()}
    </section>

    <section class="band" id="papers" aria-labelledby="papers-h">
      <div class="band-head">
        <div>
          <p class="kicker">FORMAL FOUNDATIONS &amp; LEARNING</p>
          <h2 id="papers-h">Mechanized in Lean 4, red-teamed across 21 audit rounds</h2>
        </div>
        <p class="band-desc">Spock’s Typed TLA semantics, evaluation order, stutter-invariant traces, and inductive proof rules are formalized in 2,745 lines of pure Lean 4 (<code>formal/TypedTLA/</code>, 0 <code>sorry</code>, 0 custom axioms).</p>
      </div>
      <div class="resource-grid">
        <a class="resource-card" href="/book">
          <span class="res-tag">INTERACTIVE BOOK</span>
          <h3>The Little Checker</h3>
          <p>An interactive, question-and-answer introduction to formal modeling, safety, fairness, inductive proofs, and trace validation in Spock.</p>
          <span class="res-link">Read at /book →</span>
        </a>
        <a class="resource-card" href="/paper.pdf">
          <span class="res-tag">SYSTEMS PAPER · PDF</span>
          <h3>Spock: Compiling Typed TLA to CPUs, GPUs, and SMT</h3>
          <p>Cranelift JIT, exact-state Metal &amp; CUDA/PTX tiering, EPR/CDCL/RUP + Z3 proofs, trace conformance, and full corpus evaluation.</p>
          <span class="res-link">Download /paper.pdf →</span>
        </a>
        <a class="resource-card" href="/typed-tla.pdf">
          <span class="res-tag">FOUNDATIONS PAPER · PDF</span>
          <h3>Typed Temporal Logic of Actions</h3>
          <p>Static types, partiality and well-definedness (wd-INV), finite/unbounded semantics, and the zero-<code>sorry</code> Lean 4 mechanization.</p>
          <span class="res-link">Download /typed-tla.pdf →</span>
        </a>
      </div>
    </section>
  </main>

  <footer class="footer">
    <div class="footer-left">
      <img src="/spock.svg" width="20" height="20" alt="">
      <strong>spock</strong>
      <span class="footer-ver">v0.11.0</span>
      <span class="footer-sep">·</span>
      <span>MIT / Apache-2.0</span>
    </div>
    <div class="footer-links">
      <a href="/book">Book</a>
      <a href="/paper.pdf">Systems paper</a>
      <a href="/typed-tla.pdf">Typed TLA paper</a>
      <a href="/llms.txt">llms.txt</a>
      <a href="https://github.com/leostera/spock">GitHub</a>
      <a href="https://crates.io/crates/spock-cli">crates.io</a>
      <a href="https://www.npmjs.com/package/spock-cli">npm</a>
    </div>
  </footer>
</div>
</body>
</html>
`;
}
