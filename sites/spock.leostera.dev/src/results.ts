/**
 * Measured `spock 0.8.0` benchmark tables (Apple M4 Pro, 2026-12-02) and an honest comparison
 * against TLA+/TLC, Apalache, Quint, and code-level verifiers (Kani / Verus / CBMC).
 */
import { esc } from './html.ts';

export interface CheckRow {
  spec: string;
  model: string;
  distinct: string;
  generated: string;
  cold: string;
  rate: string;
}

export interface ProveRow {
  spec: string;
  model: string;
  obligations: string;
  cold: string;
  warm: string;
  engine: string;
}

export const CHECK_BENCH: CheckRow[] = [
  {
    spec: 'tcommit.spock',
    model: 'three_rms',
    distinct: '34',
    generated: '94',
    cold: '0.01 s',
    rate: '—',
  },
  {
    spec: 'paxos.spock',
    model: 'three_acceptors',
    distinct: '3,921',
    generated: '23,467',
    cold: '0.03 s',
    rate: '0.8M/s',
  },
  {
    spec: 'bakery.spock',
    model: 'two_procs',
    distinct: '655,200',
    generated: '3,403,584',
    cold: '0.18 s',
    rate: '18.9M/s',
  },
  {
    spec: 'ewd998.spock',
    model: 'small',
    distinct: '1,520,618',
    generated: '10,507,635',
    cold: '0.68 s',
    rate: '15.5M/s',
  },
];

export const PROVE_BENCH: ProveRow[] = [
  {
    spec: 'tcommit.spock',
    model: 'three_rms',
    obligations: '5 / 5',
    cold: '0.00 s',
    warm: '0.00 s',
    engine: 'built-in EPR',
  },
  {
    spec: 'lock_hs.spock',
    model: 'two_procs',
    obligations: '134 / 134',
    cold: '0.10 s',
    warm: '0.01 s',
    engine: 'Z3 + 1D total maps',
  },
  {
    spec: 'crdt.spock',
    model: 'mc',
    obligations: '116 / 116',
    cold: '0.41 s',
    warm: '0.01 s',
    engine: 'Z3 + 2D total maps',
  },
  {
    spec: 'bakery.spock',
    model: 'two_procs',
    obligations: '777 / 777',
    cold: '0.89 s',
    warm: '0.03 s',
    engine: 'Z3 + binder bounds',
  },
];

type Cell = { mark: '✓' | '◐' | '—'; note?: string };

interface CapRow {
  label: string;
  detail: string;
  spock: Cell;
  tlc: Cell;
  apalache: Cell;
  quint: Cell;
  code: Cell;
}

const CAPS: CapRow[] = [
  {
    label: 'Static type system',
    detail: 'Structs, enums, sets, maps, ranges, abstract sorts checked up front',
    spock: { mark: '✓' },
    tlc: { mark: '—', note: 'untyped ZFC' },
    apalache: { mark: '◐', note: 'Snowcat annotations' },
    quint: { mark: '✓' },
    code: { mark: '✓', note: 'Rust / C' },
  },
  {
    label: 'Native compiled model checking',
    detail: 'Exact states, parallel BFS, zero JVM startup',
    spock: { mark: '✓', note: 'Cranelift JIT' },
    tlc: { mark: '◐', note: 'JVM, fingerprints' },
    apalache: { mark: '—', note: 'symbolic only' },
    quint: { mark: '◐', note: 'simulator + Apalache' },
    code: { mark: '—', note: 'code-level BMC' },
  },
  {
    label: 'Temporal liveness & fairness',
    detail: 'eventually, leads-to, weak & strong fairness, deadlock freedom',
    spock: { mark: '✓', note: '179/179 TLC parity' },
    tlc: { mark: '✓' },
    apalache: { mark: '◐', note: 'bounded' },
    quint: { mark: '◐', note: 'via Apalache' },
    code: { mark: '—' },
  },
  {
    label: 'Unbounded inductive proofs',
    detail: 'Prove invariants for all N with readable state CTIs',
    spock: { mark: '✓', note: 'EPR + Z3 / cvc5' },
    tlc: { mark: '—', note: 'separate TLAPS' },
    apalache: { mark: '✓', note: 'Z3' },
    quint: { mark: '◐', note: 'via Apalache' },
    code: { mark: '✓', note: 'Verus (Rust)' },
  },
  {
    label: 'Bounded symbolic checking',
    detail: 'k-step SMT unrolling for huge or open domains',
    spock: { mark: '✓', note: '--symbolic' },
    tlc: { mark: '—' },
    apalache: { mark: '✓' },
    quint: { mark: '✓', note: 'via Apalache' },
    code: { mark: '✓', note: 'Kani / CBMC' },
  },
  {
    label: 'Runtime trace validation',
    detail: 'Check real Rust & Vitest/Workers runs against the spec',
    spock: { mark: '✓', note: 'spock_trace + vitest-spock' },
    tlc: { mark: '◐', note: 'manual trace spec' },
    apalache: { mark: '◐', note: 'trace spec' },
    quint: { mark: '◐', note: 'ITF traces' },
    code: { mark: '—' },
  },
  {
    label: 'Memory / UB / low-level code',
    detail: 'Pointers, unsafe Rust, C bit-exact arithmetic, allocators',
    spock: { mark: '—', note: 'protocol layer' },
    tlc: { mark: '—' },
    apalache: { mark: '—' },
    quint: { mark: '—' },
    code: { mark: '✓', note: 'Kani / CBMC / Verus' },
  },
];

function renderCell(cell: Cell, us = false): string {
  const cls =
    (us ? 'us ' : '') + (cell.mark === '✓' ? 'yes' : cell.mark === '◐' ? 'some' : 'no');
  const note = cell.note ? `<small>${esc(cell.note)}</small>` : '';
  return `<td class="${cls}">${cell.mark}${note}</td>`;
}

export function checkTable(): string {
  const rows = CHECK_BENCH.map(
    (r) => `        <tr>
          <th scope="row"><code>${esc(r.spec)}</code><small>${esc(r.model)}</small></th>
          <td class="num">${esc(r.distinct)}</td>
          <td class="num">${esc(r.generated)}</td>
          <td class="num us">${esc(r.cold)}</td>
          <td class="num">${esc(r.rate)}</td>
        </tr>`,
  ).join('\n');
  return `    <div class="scroll">
      <table class="speed">
        <thead>
          <tr>
            <th scope="col">Spec &amp; model</th>
            <th scope="col" class="num">Distinct states</th>
            <th scope="col" class="num">Generated</th>
            <th scope="col" class="num us">Cold check</th>
            <th scope="col" class="num">Throughput</th>
          </tr>
        </thead>
        <tbody>
${rows}
        </tbody>
      </table>
    </div>`;
}

export function proveTable(): string {
  const rows = PROVE_BENCH.map(
    (r) => `        <tr>
          <th scope="row"><code>${esc(r.spec)}</code><small>${esc(r.model)}</small></th>
          <td class="num">${esc(r.obligations)}</td>
          <td class="num us">${esc(r.cold)}</td>
          <td class="num us">${esc(r.warm)}</td>
          <td>${esc(r.engine)}</td>
        </tr>`,
  ).join('\n');
  return `    <div class="scroll">
      <table class="speed">
        <thead>
          <tr>
            <th scope="col">Spec &amp; model</th>
            <th scope="col" class="num">Obligations</th>
            <th scope="col" class="num us">Cold prove</th>
            <th scope="col" class="num us">Warm cache</th>
            <th scope="col">Backend</th>
          </tr>
        </thead>
        <tbody>
${rows}
        </tbody>
      </table>
    </div>`;
}

export function capabilityTable(): string {
  const rows = CAPS.map(
    (c) => `        <tr>
          <th scope="row">${esc(c.label)}<small>${esc(c.detail)}</small></th>
          ${renderCell(c.spock, true)}
          ${renderCell(c.tlc)}
          ${renderCell(c.apalache)}
          ${renderCell(c.quint)}
          ${renderCell(c.code)}
        </tr>`,
  ).join('\n');
  return `    <div class="scroll">
      <table class="caps">
        <thead>
          <tr>
            <th scope="col">Capability</th>
            <th scope="col" class="us">spock</th>
            <th scope="col">TLC (TLA+)</th>
            <th scope="col">Apalache</th>
            <th scope="col">Quint</th>
            <th scope="col">Kani / Verus / CBMC</th>
          </tr>
        </thead>
        <tbody>
${rows}
        </tbody>
      </table>
    </div>`;
}
