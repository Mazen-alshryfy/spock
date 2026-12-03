/**
 * Measured `spock 0.11` numbers for the landing page: one table comparing every checker per
 * spec, and the GPU and proof tables. Sources: paper/spock.tex and RFD0010 (CPU, proofs, GPU BFS), and the
 * adversarial audit's cli_speed run (GPU vs CPU end to end: M4 Pro, warm, three alternated
 * rounds per model).
 */
import { esc } from './html.ts';

/** The checkers in the comparison, in column order. */
const CHECKERS = ['TLC', 'everystate', 'spock', 'spock --gpu'] as const;

/** One spec, with each checker's wall-clock seconds, or `null` where it was not measured. */
interface Compared {
  name: string;
  model: string;
  states: string;
  secs: (number | null)[];
}

const COMPARED: Compared[] = [
  { name: 'bakery', model: 'two_procs', states: '655,200', secs: [5.18, 2.29, 0.34, null] },
  { name: 'lamport_mutex', model: 'three_procs', states: '724,274', secs: [3.52, 1.24, 0.3, 0.11] },
  { name: 'paxos_commit', model: 'two_rms', states: '1,321,761', secs: [22.88, 6.0, 1.16, 0.13] },
  { name: 'cf1s_folklore', model: 'four_procs', states: '2,057,174', secs: [30.9, 6.52, 3.08, null] },
  { name: 'boulanger', model: 'three_procs', states: '7,866,982', secs: [34.87, 29.11, 4.41, null] },
  { name: 'slush', model: 'medium', states: '9,886,336', secs: [45.02, 18.03, 4.97, null] },
];

const s = (secs: number): string => (secs < 1 ? `${Math.round(secs * 1000)} ms` : `${secs.toFixed(2)} s`);

/** One checker's bar, scaled to the slowest checker on the same spec. */
function barRow(checker: string, secs: number, slowest: number, best: boolean): string {
  const ours = checker.startsWith('spock');
  const width = Math.max(1.5, (100 * secs) / slowest);
  const cls = `bar-row${ours ? ' ours' : ''}${best ? ' best' : ''}`;
  return `<div class="${cls}">
          <span class="bar-checker">${esc(checker)}</span>
          <svg class="bar-track" viewBox="0 0 100 10" preserveAspectRatio="none" aria-hidden="true"><rect class="bar-fill" width="${width.toFixed(2)}" height="10"/></svg>
          <span class="bar-time">${esc(s(secs))}</span>
        </div>`;
}

/** Every checker we have numbers for, stacked on each spec. */
export function compareCard(): string {
  const groups = COMPARED.map((r) => {
    const known = r.secs.flatMap((x, i) => (x === null ? [] : [{ checker: CHECKERS[i] ?? '', secs: x }]));
    const slowest = Math.max(...known.map((k) => k.secs));
    const best = Math.min(...known.map((k) => k.secs));
    const rows = known.map((k) => barRow(k.checker, k.secs, slowest, k.secs === best)).join('\n        ');
    return `<div class="bar-group" role="group" aria-label="${esc(r.name)}">
        <div class="bar-head"><b>${esc(r.name)}</b> <small>${esc(r.model)} · ${esc(r.states)} states</small></div>
        ${rows}
      </div>`;
  }).join('\n      ');
  return `<figure class="compare">
    <figcaption><span class="compare-title">Time to check every state</span><span class="compare-sub">Wall clock, shorter is better</span></figcaption>
    <div class="bar-groups">
      ${groups}
    </div>
    <p class="compare-note">Apple M4 Pro, 12 workers each; every checker finds the same distinct states. <code>--gpu</code> is end to end on Metal, from separate runs that alternated with spock on the CPU, and is shown where it was measured.</p>
  </figure>`;
}

/** `--gpu` against spock on the CPU, end to end, where the GPU pays off. */
export const gpuVsCpuTable = (): string =>
  table(
    ['Model', 'spock', 'spock --gpu'],
    [2],
    [
      { name: 'elevator', detail: 'safety_medium', cells: ['20.0 s', '0.32 s'] },
      { name: 'elevator', detail: 'safety_large', cells: ['56.1 s', '1.60 s'] },
      { name: 'key_value_store', detail: 'small', cells: ['3.30 s', '0.11 s'] },
      { name: 'dijkstra_mutex', detail: 'four', cells: ['8.60 s', '0.32 s'] },
      { name: 'pcon_proof', detail: 'mc', cells: ['1.93 s', '0.26 s'] },
      { name: 'ewd998', detail: 'small', cells: ['0.71 s', '0.10 s'] },
    ],
    'spock on the CPU against --gpu, end to end',
  );

interface Row {
  name: string;
  detail: string;
  cells: string[];
}

function table(head: string[], us: number[], rows: Row[], label: string): string {
  const cls = (i: number): string => (us[0] === i ? ' us' : us.includes(i) ? ' us-soft' : '');
  const th = head
    .map((h, i) => (i === 0 ? `<th scope="col">${esc(h)}</th>` : `<th scope="col" class="num${cls(i)}">${esc(h)}</th>`))
    .join('');
  const body = rows
    .map(
      (r) =>
        `<tr><th scope="row">${esc(r.name)}<small>${esc(r.detail)}</small></th>${r.cells
          .map((c, i) => `<td class="num${cls(i + 1)}">${esc(c)}</td>`)
          .join('')}</tr>`,
    )
    .join('\n');
  return `<div class="scroll"><table aria-label="${esc(label)}"><thead><tr>${th}</tr></thead><tbody>${body}</tbody></table></div>`;
}

/** GPU: breadth-first search time, with the same run's end-to-end time in parentheses. */
export const gpuTable = (): string =>
  table(
    ['Model', 'Exact states', 'TLC', 'warpspec, Metal', 'spock, M4 Pro', 'spock, RTX 2080 Ti'],
    [4, 5],
    [
      { name: 'paxos_commit', detail: 'two_rms', cells: ['1,321,761', '22.88 s', '0.030 s', '0.049 s (0.13 s)', '0.022 s (0.39 s)'] },
      { name: 'tcommit', detail: '14 resource managers', cells: ['4,799,352', '—', '—', '0.076 s (0.65 s)', '0.028 s (2.05 s)'] },
      { name: 'ewd998', detail: 'N = 4, safety only*', cells: ['248,006,200', '401.5 s*', '1.873 s', '1.326 s (2.2 s)', '0.702 s (1.24 s)'] },
      { name: 'key_value_store', detail: 'k2v2t4', cells: ['343,576,953', '—', '—', '3.310 s (4.0 s)', '1.916 s (3.21 s)'] },
      { name: 'lamport_mutex', detail: 'N = 4', cells: ['561,679,480', '1,824 s', '19.175 s', '13.172 s', 'out of memory'] },
    ],
    'GPU breadth-first search time',
  );

/** Proofs: every obligation, cold and from the cache. */
export const proveTable = (): string =>
  table(
    ['Model', 'Obligations', 'Cold', 'Cached'],
    [2, 3],
    [
      { name: 'tcommit', detail: 'three_rms', cells: ['5', '0.00 s', '0.00 s'] },
      { name: 'lock_hs', detail: 'two_procs', cells: ['134', '0.12 s', '0.01 s'] },
      { name: 'simple', detail: 'five', cells: ['48', '0.16 s', '0.03 s'] },
      { name: 'crdt', detail: 'mc', cells: ['116', '0.36 s', '0.01 s'] },
      { name: 'bakery', detail: 'two_procs', cells: ['777', '0.49 s', '0.03 s'] },
    ],
    'spock prove time',
  );
