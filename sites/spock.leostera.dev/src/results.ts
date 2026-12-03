/**
 * Measured `spock 0.11.0` numbers for the landing page. CPU and proof rows: idle Apple M4 Pro,
 * 12 workers. GPU rows: the same M4 Pro (Metal) and an NVIDIA RTX 2080 Ti (CUDA); BFS time,
 * with the run's own end-to-end time in parentheses. Sources: paper/spock.tex, RFD0010.
 */
import { esc } from './html.ts';

interface Row {
  cells: string[];
  /** Index of the cell to emphasise (spock's result), if any. */
  em?: number;
}

const GPU_HEAD = ['Model', 'Exact states', 'TLC, 12 workers', 'warpspec, Metal', 'spock, M4 Pro Metal', 'spock, RTX 2080 Ti'];
const GPU_ROWS: Row[] = [
  { cells: ['paxos_commit two_rms', '1,321,761', '22.88 s', '0.030 s', '0.049 s (0.13 s)', '0.022 s (0.39 s)'] },
  { cells: ['tcommit, 14 RMs', '4,799,352', '—', '—', '0.076 s (0.65 s)', '0.028 s (2.05 s)'] },
  { cells: ['ewd998, N = 4, safety*', '248,006,200', '401.5 s*', '1.873 s', '1.326 s (2.2 s)', '0.702 s (1.24 s)'], em: 4 },
  { cells: ['key_value_store k2v2t4', '343,576,953', '—', '—', '3.310 s (4.0 s)', '1.916 s (3.21 s)'] },
  { cells: ['lamport_mutex, N = 4', '561,679,480', '1,824 s', '19.175 s', '13.172 s', 'out of memory, 11 GiB'], em: 4 },
];

const CPU_HEAD = ['Model', 'Distinct states', 'TLC', 'everystate', 'spock'];
const CPU_ROWS: Row[] = [
  { cells: ['bakery two_procs', '655,200', '5.18 s', '2.29 s', '0.34 s'], em: 4 },
  { cells: ['lamport_mutex three_procs', '724,274', '3.52 s', '1.24 s', '0.30 s'], em: 4 },
  { cells: ['paxos_commit two_rms', '1,321,761', '22.88 s', '6.00 s', '1.16 s'], em: 4 },
  { cells: ['cf1s_folklore four_procs', '2,057,174', '30.90 s', '6.52 s', '3.08 s'], em: 4 },
  { cells: ['boulanger three_procs', '7,866,982', '34.87 s', '29.11 s', '4.41 s'], em: 4 },
  { cells: ['slush medium', '9,886,336', '45.02 s', '18.03 s', '4.97 s'], em: 4 },
];

const PROVE_HEAD = ['Model', 'Obligations', 'Cold', 'Cached'];
const PROVE_ROWS: Row[] = [
  { cells: ['tcommit three_rms', '5', '0.00 s', '0.00 s'] },
  { cells: ['lock_hs two_procs', '134', '0.12 s', '0.01 s'] },
  { cells: ['simple five', '48', '0.16 s', '0.03 s'] },
  { cells: ['crdt mc', '116', '0.36 s', '0.01 s'] },
  { cells: ['bakery two_procs', '777', '0.49 s', '0.03 s'] },
];

function table(head: string[], rows: Row[], caption: string): string {
  const th = head.map((h, i) => `<th scope="col"${i ? ' class="n"' : ''}>${esc(h)}</th>`).join('');
  const body = rows
    .map(
      (r) =>
        `<tr>${r.cells
          .map((c, i) =>
            i === 0
              ? `<th scope="row"><code>${esc(c)}</code></th>`
              : `<td class="n${r.em === i ? ' em' : ''}">${esc(c)}</td>`,
          )
          .join('')}</tr>`,
    )
    .join('\n');
  return `<div class="table"><table><caption>${esc(caption)}</caption><thead><tr>${th}</tr></thead><tbody>${body}</tbody></table></div>`;
}

export const gpuTable = (): string =>
  table(GPU_HEAD, GPU_ROWS, 'spock check --gpu: breadth-first search time, end-to-end in parentheses');
export const cpuTable = (): string =>
  table(CPU_HEAD, CPU_ROWS, 'spock check on the CPU: wall-clock, 12 workers each');
export const proveTable = (): string =>
  table(PROVE_HEAD, PROVE_ROWS, 'spock prove: every obligation, for any N');
