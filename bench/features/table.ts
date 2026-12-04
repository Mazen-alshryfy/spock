// Print the median of measured subprocess wall times only, in ms. No table of partial successes.
import { readFileSync } from 'node:fs';
import type { Point } from './run.ts';

const data = JSON.parse(readFileSync(process.argv[2]!, 'utf8'));
if (!data.completed || data.schemaVersion !== 1) throw Error('incomplete or unknown benchmark');
console.log('case\tanswer\tJIT ms\tVM ms\tother ms\tother');
for (const p of data.points as Point[]) {
  const cells = ['jit', 'vm', p.port].map(t => {
    const samples = p.samples.filter(s => s.target === t);
    if (samples.length !== data.config.repeats + 1 || samples.some(s => s.error || s.answer?.holds !== p.expected))
      throw Error(`missing verdict on ${p.id}/${t}`);
    const xs = samples.filter(s => s.round > 0).map(s => s.wallMs).sort((a, b) => a - b);
    const mid = Math.floor(xs.length / 2);
    const median = xs.length % 2 === 0 ? (xs[mid - 1]! + xs[mid]!) / 2 : xs[mid]!;
    return median.toFixed(1);
  });
  console.log([p.id, p.expected, ...cells, p.port].join('\t'));
}
