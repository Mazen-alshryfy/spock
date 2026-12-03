/**
 * Measured `spock 0.11.0` benchmark tables (Apple M4 Pro 12-core CPU / 16-core Metal 4 GPU,
 * 48 GiB Unified Memory; NVIDIA GeForce RTX 2080 Ti CUDA/PTX, 11 GiB GDDR6) and an honest
 * comparison against TLC, WarpSpec, Apalache, Quint, Ivy, and code-level verifiers.
 */
import { esc } from './html.ts';

export interface GpuRow {
  spec: string;
  tier: string;
  distinct: string;
  tlc: string;
  warpspec: string;
  metal: string;
  cuda: string;
  cudaWins?: boolean;
  metalWins?: boolean;
}

export interface CpuRow {
  spec: string;
  model: string;
  distinct: string;
  tlc: string;
  everystate: string;
  spock: string;
  speedup: string;
}

export interface ProveRow {
  spec: string;
  model: string;
  obligations: string;
  cold: string;
  warm: string;
  engine: string;
}

export const GPU_BENCH: GpuRow[] = [
  {
    spec: 'paxos_commit (two_rms)',
    tier: 'SLAB (6w)',
    distinct: '1,321,761',
    tlc: '22.88 s',
    warpspec: '0.030 s',
    metal: '0.045 s (0.10 s w)',
    cuda: '0.022 s (0.40 s w)',
  },
  {
    spec: 'tcommit (RM = 14)',
    tier: 'QUOT32 (28b)',
    distinct: '4,799,352',
    tlc: '—',
    warpspec: '—',
    metal: '0.076 s (0.65 s c)',
    cuda: '0.028 s (2.05 s c)',
  },
  {
    spec: 'ewd998 (N = 4, safety)†',
    tier: 'QUOT32 (49b)',
    distinct: '248,006,200',
    tlc: '401.50 s†',
    warpspec: '1.873 s',
    metal: '1.326 s (2.2 s c)',
    cuda: '0.702 s (1.24 s w)',
    metalWins: true,
  },
  {
    spec: 'key_value_store (k2v2t4)',
    tier: 'QUOT32 (40b)',
    distinct: '343,576,953',
    tlc: '—',
    warpspec: '—',
    metal: '3.310 s (4.0 s c)',
    cuda: '1.916 s (3.21 s c)',
  },
  {
    spec: 'lamport_mutex (N = 4, C = 5)',
    tier: 'SLAB (12w)',
    distinct: '561,679,480',
    tlc: '1,824.0 s',
    warpspec: '19.175 s',
    metal: '13.172 s',
    cuda: 'OOM (>11 GiB)',
    metalWins: true,
  },
];

export const CPU_BENCH: CpuRow[] = [
  {
    spec: 'bakery',
    model: 'two_procs',
    distinct: '655,200',
    tlc: '5.18 s',
    everystate: '2.29 s',
    spock: '0.34 s',
    speedup: '15.2×',
  },
  {
    spec: 'lamport_mutex',
    model: 'three_procs',
    distinct: '724,274',
    tlc: '3.52 s',
    everystate: '1.24 s',
    spock: '0.30 s',
    speedup: '11.7×',
  },
  {
    spec: 'paxos_commit',
    model: 'two_rms',
    distinct: '1,321,761',
    tlc: '22.88 s',
    everystate: '6.00 s',
    spock: '1.16 s',
    speedup: '19.7×',
  },
  {
    spec: 'cf1s_folklore',
    model: 'four_procs',
    distinct: '2,057,174',
    tlc: '30.90 s',
    everystate: '6.52 s',
    spock: '3.08 s',
    speedup: '10.0×',
  },
  {
    spec: 'boulanger',
    model: 'three_procs',
    distinct: '7,866,982',
    tlc: '34.87 s',
    everystate: '29.11 s',
    spock: '4.41 s',
    speedup: '7.9×',
  },
  {
    spec: 'slush',
    model: 'medium',
    distinct: '9,886,336',
    tlc: '45.02 s',
    everystate: '18.03 s',
    spock: '4.97 s',
    speedup: '9.1×',
  },
];

export const PROVE_BENCH: ProveRow[] = [
  {
    spec: 'tcommit',
    model: 'three_rms',
    obligations: '5 / 5',
    cold: '0.00 s',
    warm: '0.00 s',
    engine: 'pure-Rust EPR',
  },
  {
    spec: 'lock_hs',
    model: 'two_procs',
    obligations: '134 / 134',
    cold: '0.12 s',
    warm: '0.01 s',
    engine: 'Z3 + 1D total maps',
  },
  {
    spec: 'simple',
    model: 'five',
    obligations: '48 / 48',
    cold: '0.16 s',
    warm: '0.03 s',
    engine: 'Z3 (quantified)',
  },
  {
    spec: 'simple_regular',
    model: 'eight',
    obligations: '79 / 79',
    cold: '0.26 s',
    warm: '0.03 s',
    engine: 'Z3 (quantified)',
  },
  {
    spec: 'crdt',
    model: 'mc',
    obligations: '116 / 116',
    cold: '0.36 s',
    warm: '0.01 s',
    engine: 'Z3 + 2D total maps',
  },
  {
    spec: 'bakery',
    model: 'two_procs',
    obligations: '777 / 777',
    cold: '0.49 s',
    warm: '0.03 s',
    engine: 'Z3 + 2-stage wd + intervals',
  },
];

type Cell = { mark: '✓' | '◐' | '—'; note?: string };

interface CapRow {
  label: string;
  detail: string;
  spock: Cell;
  tlc: Cell;
  warpspec: Cell;
  apalache: Cell;
  quint: Cell;
  code: Cell;
}

const CAPS: CapRow[] = [
  {
    label: 'Static type system',
    detail: 'Structs, tagged sums, sets, maps, ranges, abstract sorts checked before search',
    spock: { mark: '✓' },
    tlc: { mark: '—', note: 'untyped ZFC' },
    warpspec: { mark: '—', note: 'TLA+ TypeOK' },
    apalache: { mark: '◐', note: 'Snowcat' },
    quint: { mark: '✓' },
    code: { mark: '✓', note: 'Rust / C' },
  },
  {
    label: 'Exact-state CPU + GPU checking',
    detail: 'Cranelift JIT CPU + Metal 3.2 & CUDA/PTX GPU with zero lossy fingerprints',
    spock: { mark: '✓', note: '100% exact' },
    tlc: { mark: '◐', note: 'JVM, fp64' },
    warpspec: { mark: '◐', note: 'GPU, fp64' },
    apalache: { mark: '—', note: 'symbolic' },
    quint: { mark: '◐', note: 'simulator' },
    code: { mark: '—', note: 'code BMC' },
  },
  {
    label: 'Temporal liveness & fairness',
    detail: 'eventually, leads-to, WF/SF fairness, Tarjan SCC lasso traces',
    spock: { mark: '✓', note: '179/179 parity' },
    tlc: { mark: '✓' },
    warpspec: { mark: '—', note: 'safety only' },
    apalache: { mark: '◐', note: 'bounded' },
    quint: { mark: '◐', note: 'via Apalache' },
    code: { mark: '—' },
  },
  {
    label: 'Unbounded inductive proofs',
    detail: 'Prove invariants for all N with well-definedness checks & CTI triage',
    spock: { mark: '✓', note: 'EPR + Z3/cvc5' },
    tlc: { mark: '—', note: 'separate TLAPS' },
    warpspec: { mark: '—' },
    apalache: { mark: '✓', note: 'Z3' },
    quint: { mark: '◐', note: 'via Apalache' },
    code: { mark: '✓', note: 'Verus' },
  },
  {
    label: 'Bounded symbolic checking',
    detail: 'k-step SMT unrolling for huge or open domains',
    spock: { mark: '✓', note: '--symbolic' },
    tlc: { mark: '—' },
    warpspec: { mark: '—' },
    apalache: { mark: '✓' },
    quint: { mark: '✓', note: 'via Apalache' },
    code: { mark: '✓', note: 'Kani / CBMC' },
  },
  {
    label: 'Production trace conformance',
    detail: 'Rust tracing/log/OTel & Vitest/Cloudflare Workers with coverage gates',
    spock: { mark: '✓', note: 'Rust & TS' },
    tlc: { mark: '◐', note: 'manual' },
    warpspec: { mark: '—' },
    apalache: { mark: '◐', note: 'manual' },
    quint: { mark: '◐', note: 'ITF traces' },
    code: { mark: '—', note: 'is code' },
  },
  {
    label: 'Low-level memory / UB proofs',
    detail: 'Unsafe pointers, allocators, parsers, and integer UB in implementation code',
    spock: { mark: '—', note: 'protocol layer' },
    tlc: { mark: '—' },
    warpspec: { mark: '—' },
    apalache: { mark: '—' },
    quint: { mark: '—' },
    code: { mark: '✓', note: 'Kani / Verus' },
  },
];

function cell(c: Cell, accent = false): string {
  const cls = c.mark === '✓' ? (accent ? 'c-ok c-accent' : 'c-ok') : c.mark === '◐' ? 'c-part' : 'c-no';
  const note = c.note ? `<small>${esc(c.note)}</small>` : '';
  return `<td class="cap-cell ${cls}"><span>${c.mark}</span>${note}</td>`;
}

export function gpuTable(): string {
  const rows = GPU_BENCH.map(
    (r) => `<tr>
      <th scope="row"><code>${esc(r.spec)}</code></th>
      <td><span class="tier-pill">${esc(r.tier)}</span></td>
      <td class="num">${esc(r.distinct)}</td>
      <td class="num muted">${esc(r.tlc)}</td>
      <td class="num muted">${esc(r.warpspec)}</td>
      <td class="num${r.metalWins ? ' win' : ''}">${esc(r.metal)}</td>
      <td class="num${r.cudaWins ? ' win' : ''}">${esc(r.cuda)}</td>
    </tr>`,
  ).join('\n');

  return `<div class="table-wrap"><table class="data-table">
    <thead><tr>
      <th scope="col">Benchmark</th>
      <th scope="col">Tier</th>
      <th scope="col" class="num">Exact states</th>
      <th scope="col" class="num">TLC (12w)</th>
      <th scope="col" class="num">warpspec Metal (fp64)</th>
      <th scope="col" class="num">spock M4 Pro Metal</th>
      <th scope="col" class="num">spock RTX 2080 Ti CUDA</th>
    </tr></thead>
    <tbody>${rows}</tbody>
  </table></div>
  <p class="table-note">BFS kernel times with same-run end-to-end <em>w</em>=warm / <em>c</em>=cold wall-clock in parentheses. 100% exact states — zero lossy 64-bit fingerprints. <code>warpspec</code> ran on M4 Pro Metal (lossy 64-bit fingerprints); RTX 2080 Ti CUDA runs on discrete 616 GB/s GDDR6 (compare same-hardware columns directly). †TLC’s <code>EWD998.cfg</code> also checks <code>Liveness</code> and <code>TDSpec</code>; GPU runs check safety only. CUDA cold wall-clock clears <code>~/.cache/spock/cuda-ptx</code> while <code>~/.nv/ComputeCache</code> retains driver SASS.</p>`;
}

export function cpuTable(): string {
  const rows = CPU_BENCH.map(
    (r) => `<tr>
      <th scope="row"><code>${esc(r.spec)}</code> <span class="sub-m">${esc(r.model)}</span></th>
      <td class="num">${esc(r.distinct)}</td>
      <td class="num muted">${esc(r.tlc)}</td>
      <td class="num muted">${esc(r.everystate)}</td>
      <td class="num win">${esc(r.spock)}</td>
      <td class="num badge-col"><span class="delta">${esc(r.speedup)}</span></td>
    </tr>`,
  ).join('\n');

  return `<div class="table-wrap"><table class="data-table">
    <thead><tr>
      <th scope="col">Spec</th>
      <th scope="col" class="num">Distinct</th>
      <th scope="col" class="num">TLC 12w</th>
      <th scope="col" class="num">everystate</th>
      <th scope="col" class="num">spock 12w</th>
      <th scope="col" class="num">vs TLC</th>
    </tr></thead>
    <tbody>${rows}</tbody>
  </table></div>`;
}

export function proveTable(): string {
  const rows = PROVE_BENCH.map(
    (r) => `<tr>
      <th scope="row"><code>${esc(r.spec)}</code> <span class="sub-m">${esc(r.model)}</span></th>
      <td class="num">${esc(r.obligations)}</td>
      <td class="num">${esc(r.cold)}</td>
      <td class="num win">${esc(r.warm)}</td>
      <td class="muted">${esc(r.engine)}</td>
    </tr>`,
  ).join('\n');

  return `<div class="table-wrap"><table class="data-table">
    <thead><tr>
      <th scope="col">Spec</th>
      <th scope="col" class="num">VCs</th>
      <th scope="col" class="num">Cold</th>
      <th scope="col" class="num">Warm</th>
      <th scope="col">Discharge path</th>
    </tr></thead>
    <tbody>${rows}</tbody>
  </table></div>`;
}

export function capabilityTable(): string {
  const rows = CAPS.map(
    (r) => `<tr>
      <th scope="row"><strong>${esc(r.label)}</strong><small>${esc(r.detail)}</small></th>
      ${cell(r.spock, true)}
      ${cell(r.tlc)}
      ${cell(r.warpspec)}
      ${cell(r.apalache)}
      ${cell(r.quint)}
      ${cell(r.code)}
    </tr>`,
  ).join('\n');

  return `<div class="table-wrap"><table class="data-table cap-table">
    <thead><tr>
      <th scope="col">Capability</th>
      <th scope="col" class="col-spock">spock</th>
      <th scope="col">TLC</th>
      <th scope="col">WarpSpec</th>
      <th scope="col">Apalache</th>
      <th scope="col">Quint</th>
      <th scope="col">Kani / Verus</th>
    </tr></thead>
    <tbody>${rows}</tbody>
  </table></div>`;
}
