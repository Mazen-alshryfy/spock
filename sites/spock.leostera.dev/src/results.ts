/**
 * Measured `spock 0.11` numbers for the landing page, as a bar card with three views and the
 * tables behind it. Sources: paper/spock.tex and RFD0010 (CPU, proofs, GPU BFS), and the
 * adversarial audit's cli_speed run (GPU vs CPU end to end: M4 Pro, warm, three alternated
 * rounds per model).
 */
import { esc } from './html.ts';

interface Bar {
  name: string;
  size: string;
  other: { label: string; secs: number };
  spock: { label: string; secs: number };
}

/** A view of the bar card: one comparison per model, spock's bar scaled to the other's. */
interface BarView {
  id: string;
  button: string;
  title: string;
  sub: string;
  bars: Bar[];
  note: string;
}

const s = (secs: number): string => (secs < 1 ? `${Math.round(secs * 1000)} ms` : `${secs.toFixed(2)} s`);

const VIEWS: BarView[] = [
  {
    id: 'cpu',
    button: 'vs everystate',
    title: 'Time to check every state',
    sub: 'Fastest other = 100%',
    bars: [
      { name: 'bakery', size: 'two_procs, 655K states', other: { label: 'everystate', secs: 2.29 }, spock: { label: 'spock', secs: 0.34 } },
      { name: 'boulanger', size: 'three_procs, 7.9M states', other: { label: 'everystate', secs: 29.11 }, spock: { label: 'spock', secs: 4.41 } },
      { name: 'paxos_commit', size: 'two_rms, 1.3M states', other: { label: 'everystate', secs: 6.0 }, spock: { label: 'spock', secs: 1.16 } },
      { name: 'lamport_mutex', size: 'three_procs, 724K states', other: { label: 'everystate', secs: 1.24 }, spock: { label: 'spock', secs: 0.3 } },
      { name: 'slush', size: 'medium, 9.9M states', other: { label: 'everystate', secs: 18.03 }, spock: { label: 'spock', secs: 4.97 } },
      { name: 'cf1s_folklore', size: 'four_procs, 2.1M states', other: { label: 'everystate', secs: 6.52 }, spock: { label: 'spock', secs: 3.08 } },
    ],
    note: 'Wall clock on an Apple M4 Pro, 12 workers each. everystate is the fastest other checker on every model here; TLC is slower still.',
  },
  {
    id: 'tlc',
    button: 'vs TLC',
    title: 'Time to check every state',
    sub: 'TLC = 100%',
    bars: [
      { name: 'paxos_commit', size: 'two_rms, 1.3M states', other: { label: 'TLC', secs: 22.88 }, spock: { label: 'spock', secs: 1.16 } },
      { name: 'bakery', size: 'two_procs, 655K states', other: { label: 'TLC', secs: 5.18 }, spock: { label: 'spock', secs: 0.34 } },
      { name: 'lamport_mutex', size: 'three_procs, 724K states', other: { label: 'TLC', secs: 3.52 }, spock: { label: 'spock', secs: 0.3 } },
      { name: 'cf1s_folklore', size: 'four_procs, 2.1M states', other: { label: 'TLC', secs: 30.9 }, spock: { label: 'spock', secs: 3.08 } },
      { name: 'slush', size: 'medium, 9.9M states', other: { label: 'TLC', secs: 45.02 }, spock: { label: 'spock', secs: 4.97 } },
      { name: 'boulanger', size: 'three_procs, 7.9M states', other: { label: 'TLC', secs: 34.87 }, spock: { label: 'spock', secs: 4.41 } },
    ],
    note: 'Wall clock on an Apple M4 Pro, 12 workers each, same models and same distinct-state counts.',
  },
  {
    id: 'gpu',
    button: '--gpu vs CPU',
    title: 'Time to check, with --gpu',
    sub: 'spock on the CPU = 100%',
    bars: [
      { name: 'elevator', size: 'safety_medium', other: { label: 'CPU', secs: 20.0 }, spock: { label: '--gpu', secs: 0.32 } },
      { name: 'elevator', size: 'safety_large', other: { label: 'CPU', secs: 56.1 }, spock: { label: '--gpu', secs: 1.6 } },
      { name: 'key_value_store', size: 'small', other: { label: 'CPU', secs: 3.3 }, spock: { label: '--gpu', secs: 0.11 } },
      { name: 'dijkstra_mutex', size: 'four', other: { label: 'CPU', secs: 8.6 }, spock: { label: '--gpu', secs: 0.32 } },
      { name: 'paxos_commit', size: 'two_rms', other: { label: 'CPU', secs: 1.17 }, spock: { label: '--gpu', secs: 0.13 } },
      { name: 'pcon_proof', size: 'mc', other: { label: 'CPU', secs: 1.93 }, spock: { label: '--gpu', secs: 0.26 } },
      { name: 'ewd998', size: 'small', other: { label: 'CPU', secs: 0.71 }, spock: { label: '--gpu', secs: 0.1 } },
      { name: 'lamport_mutex', size: 'three_procs', other: { label: 'CPU', secs: 0.38 }, spock: { label: '--gpu', secs: 0.11 } },
    ],
    note: 'End to end, warm, on one Apple M4 Pro: 12 CPU workers against Metal, in alternating runs. Starting the GPU costs 30–70 ms, so --gpu pays off only past about 70 ms of CPU time. It is faster on 9 of the 52 GPU-eligible corpus models; these are 8 of them, and the ninth ties.',
  },
];

function barRow(label: string, secs: number, width: number, us: boolean): string {
  return `<div class="bar-row">
          <span class="bar-engine${us ? ' us-label' : ''}">${esc(label)}</span>
          <svg class="bar-track" viewBox="0 0 100 10" preserveAspectRatio="none" aria-hidden="true"><rect class="bar-fill ${us ? 'us' : 'other'}" width="${width.toFixed(2)}" height="10"/></svg>
          <span class="bar-val${us ? ' us-val' : ''}">${esc(s(secs))}</span>
        </div>`;
}

function barGroup(b: Bar): string {
  const ratio = b.other.secs / b.spock.secs;
  return `<div class="bar-group">
        <div class="bar-head">
          <span class="bar-title"><b>${esc(b.name)}</b> <small>${esc(b.size)}</small></span>
          <span class="bar-badge">${ratio.toFixed(1)}× faster</span>
        </div>
        ${barRow(b.other.label, b.other.secs, 100, false)}
        ${barRow(b.spock.label, b.spock.secs, (100 * b.spock.secs) / b.other.secs, true)}
      </div>`;
}

/** The bar card with its view switch; the first view is shown. */
export function benchCard(): string {
  const buttons = VIEWS.map(
    (v, i) => `<button type="button" class="mode-btn" data-mode="${v.id}" aria-pressed="${i === 0}">${esc(v.button)}</button>`,
  ).join('');
  const heads = VIEWS.map(
    (v, i) =>
      `<span class="bench-card-title" data-mode-title="${v.id}"${i ? ' hidden' : ''}>${esc(v.title)}</span><span class="bench-card-sub" data-mode-sub="${v.id}"${i ? ' hidden' : ''}>${esc(v.sub)}</span>`,
  ).join('');
  const panels = VIEWS.map(
    (v, i) =>
      `<div class="bar-panel" data-mode-panel="${v.id}"${i ? ' hidden' : ''}>
      ${v.bars.map(barGroup).join('\n      ')}
      <p class="bar-note">${esc(v.note)}</p>
    </div>`,
  ).join('\n    ');
  return `<div class="mode-switch-wrap"><div class="mode-switch" role="group" aria-label="Comparison">${buttons}</div></div>
  <figure class="bench-card">
    <figcaption class="bench-card-head">${heads}</figcaption>
    ${panels}
  </figure>`;
}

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

/** CPU: every engine at 12 workers on the M4 Pro. */
export const cpuTable = (): string =>
  table(
    ['Model', 'Distinct states', 'TLC', 'everystate', 'spock'],
    [4],
    [
      { name: 'bakery', detail: 'two_procs', cells: ['655,200', '5.18 s', '2.29 s', '0.34 s'] },
      { name: 'lamport_mutex', detail: 'three_procs', cells: ['724,274', '3.52 s', '1.24 s', '0.30 s'] },
      { name: 'paxos_commit', detail: 'two_rms', cells: ['1,321,761', '22.88 s', '6.00 s', '1.16 s'] },
      { name: 'cf1s_folklore', detail: 'four_procs', cells: ['2,057,174', '30.90 s', '6.52 s', '3.08 s'] },
      { name: 'boulanger', detail: 'three_procs', cells: ['7,866,982', '34.87 s', '29.11 s', '4.41 s'] },
      { name: 'slush', detail: 'medium', cells: ['9,886,336', '45.02 s', '18.03 s', '4.97 s'] },
    ],
    'CPU wall clock, 12 workers',
  );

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
