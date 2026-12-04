// Print measured end-to-end medians and, optionally, draw six representative comparisons.
import { readFileSync, writeFileSync } from 'node:fs';
import type { Point } from './run.ts';

function median(p: Point, target: string, repeats: number) {
  const runs = p.samples.filter(s => s.target === target).sort((a, b) => a.round - b.round);
  if (runs.length !== repeats + 1 || runs.some((s, i) => s.round !== i || s.error || s.answer?.holds !== p.expected
      || !Number.isFinite(s.wallMs) || s.wallMs < 0)) throw Error(`missing valid sample for ${p.id}/${target}`);
  const xs = runs.slice(1).map(s => s.wallMs).sort((a, b) => a - b);
  const m = Math.floor(xs.length / 2);
  return xs.length % 2 ? xs[m]! : (xs[m - 1]! + xs[m]!) / 2;
}

const panels = new Map([
  ['fleet-repair-14', 'Can every fleet recover? · 16,384 states'],
  ['bounded-af-on-time-256', 'Deadline · 256 state changes'],
  ['past-signoff-bypass-256', 'Sign-off bypass · path through a join'],
  ['word-wrap-modulo-256', 'Byte wrap · native unsigned words'],
  ['retry-almost-surely-only-512', 'Almost-sure delivery · 512 stages'],
  ['quint-byte-range', 'Byte range · Quint encodes the wrap'],
]);

const data = JSON.parse(readFileSync(process.argv[2]!, 'utf8'));
if (!data.completed || data.schemaVersion !== 1 || !(data.config.repeats > 0)) throw Error('incomplete or unknown benchmark');
console.log('case\tanswer\tJIT ms\tVM ms\tother ms\tother');
const tiles: string[] = [];
const portLabels: Record<string, string> = { nusmv: 'NuSMV', prism: 'PRISM', quint: 'Quint → TLC' };
for (const p of data.points as Point[]) {
  const values = ['jit', 'vm', p.port].map(t => median(p, t, data.config.repeats));
  console.log([p.id, p.expected, ...values.map(x => x.toFixed(1)), p.port].join('\t'));
  const title = panels.get(p.id);
  if (!title) continue;
  const otherName = portLabels[p.port];
  if (!otherName) throw Error('unknown comparator');
  const left = 24 + (tiles.length % 2) * 382, top = 101 + Math.floor(tiles.length / 2) * 130;
  const bars = ['Spock JIT', 'Spock VM', otherName].map((label, i) => {
    const ms = values[i]!, width = 165 * ms / Math.max(...values), y = 26 + 24 * i;
    return `<text x="0" y="${y + 11}">${label}</text><rect x="86" y="${y}" height="13" width="${width.toFixed(2)}" fill="${['#167282', '#559ba5', '#965329'][i]}"/><text x="${92 + width}" y="${y + 11}">${ms.toFixed(1)} ms</text>`;
  });
  tiles.push(`<g transform="translate(${left} ${top})"><text font-weight="bold" font-size="14">${title}</text>${bars.join('')}</g>`);
}
if (process.argv[3]) {
  if (!tiles.length) throw Error('no chart cases in run');
  const height = 109 + Math.ceil(tiles.length / 2) * 130;
  writeFileSync(process.argv[3], `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 770 ${height}" role="img" aria-labelledby="title desc">
<title id="title">Time to check the same finite question</title>
<desc id="desc">Median full CLI wall time in milliseconds. Each group has its own zero-based linear scale. For all cases and individual samples, use the accompanying JSON.</desc>
<rect width="100%" height="100%" fill="#faf9f5"/><g font-family="system-ui,sans-serif" font-size="12" fill="#192c30">
<text x="24" y="37" font-weight="bold" font-size="23">Time to check the same finite question</text>
<text x="24" y="62">Full CLI wall time · one worker · ${data.config.repeats} measured runs · median · independent zero-based scales</text>
${tiles.join('\n')}
</g></svg>\n`);
}
