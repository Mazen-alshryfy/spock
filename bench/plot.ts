// Draws a run of bench/run.ts: one chart per model, wall seconds against workers, spock and
// TLC on the same linear axes from zero, each point the median with a bar from the fastest to
// the slowest run. Prints a table of the medians and ranges, with parity.
//
//   node bench/plot.ts bench/results/RUN.json [OTHER.json...]   # writes bench/results/RUN.svg
//
// Points from the other files are added, so a run of spock alone can be drawn against an
// earlier run of TLC. A point in RUN.json wins over the same point in another file.

import { readFileSync, writeFileSync } from "node:fs";

interface Answer {
  kind: string;
  distinct: number | null;
  depth: number | null;
}
interface Run {
  wallSeconds: number;
  answer: Answer;
}
interface Point {
  model: string;
  spock: string;
  engine: "spock" | "tlc";
  workers: number;
  runs: Run[];
}

const [file, ...others] = process.argv.slice(2);
if (!file) {
  console.error("usage: node bench/plot.ts bench/results/RUN.json [OTHER.json...]");
  process.exit(2);
}
const results = JSON.parse(readFileSync(file, "utf8"));
const points: Point[] = [...results.points];
const sources = [`${file.split("/").pop()} at ${results.commit.slice(0, 7)}`];
for (const other of others) {
  const more = JSON.parse(readFileSync(other, "utf8"));
  const key = (p: Point) => `${p.spock} ${p.engine} ${p.workers}`;
  const have = new Set(points.map(key));
  const added = (more.points as Point[]).filter((p) => !have.has(key(p)));
  points.push(...added);
  if (added.length) sources.push(`${other.split("/").pop()} at ${more.commit.slice(0, 7)}`);
}

const median = (xs: number[]): number => {
  const s = [...xs].sort((a, b) => a - b);
  return s.length % 2 ? s[(s.length - 1) / 2] : (s[s.length / 2 - 1] + s[s.length / 2]) / 2;
};
const wall = (p: Point) => median(p.runs.map((r) => r.wallSeconds));
const fastest = (p: Point) => Math.min(...p.runs.map((r) => r.wallSeconds));
const slowest = (p: Point) => Math.max(...p.runs.map((r) => r.wallSeconds));
const specs = [...new Set(points.map((p) => p.spock))];
const workers = [...new Set(points.map((p) => p.workers))].sort((a, b) => a - b);
const find = (spec: string, engine: string, w: number) =>
  points.find((p) => p.spock === spec && p.engine === engine && p.workers === w);

// Parity: spock's answer against TLC's with one worker, whose depth is exact.
const parity = (spec: string): string => {
  const tlc = find(spec, "tlc", 1)?.runs[0]?.answer;
  const spock = points.find((p) => p.spock === spec && p.engine === "spock")?.runs[0]?.answer;
  if (!tlc || !spock) return "n/a";
  const same =
    tlc.kind === spock.kind && tlc.distinct === spock.distinct && tlc.depth === spock.depth;
  return same ? "same" : `DIFFERS (spock ${spock.kind} ${spock.distinct}/${spock.depth}, TLC ${tlc.kind} ${tlc.distinct}/${tlc.depth})`;
};

// The table.
const fmt = (s: number | undefined) => (s === undefined ? "" : s < 10 ? s.toFixed(2) : s.toFixed(1));
const cell = (p: Point | undefined) =>
  p ? `${fmt(wall(p))} (${fmt(fastest(p))}–${fmt(slowest(p))})` : "";
console.log(`Median wall seconds, with the fastest and slowest runs in parentheses. From ${sources.join(" and ")}.\n`);
console.log(`| spec | answer | workers | spock (s) | TLC (s) | TLC / spock | parity |`);
console.log(`|---|---|---|---|---|---|---|`);
for (const spec of specs) {
  const a = points.find((p) => p.spock === spec)?.runs[0]?.answer;
  for (const w of workers) {
    const s = find(spec, "spock", w);
    const t = find(spec, "tlc", w);
    const ratio = s && t ? `${(wall(t) / wall(s)).toFixed(1)}x` : "";
    const answer = a ? `${a.kind}, ${a.distinct?.toLocaleString("en")} states, depth ${a.depth}` : "";
    console.log(`| ${spec} | ${w === workers[0] ? answer : ""} | ${w} | ${cell(s)} | ${cell(t)} | ${ratio} | ${w === workers[0] ? parity(spec) : ""} |`);
  }
}

// The charts: one per spec, in a grid.
const W = 420, H = 300, M = { l: 56, r: 16, t: 36, b: 44 };
const cols = 2;
const rows = Math.ceil(specs.length / cols);
const colors = { spock: "#2563eb", tlc: "#ea580c" };
let svg = `<svg xmlns="http://www.w3.org/2000/svg" width="${W * cols}" height="${H * rows + 40}" font-family="sans-serif" font-size="12">`;
svg += `<rect width="100%" height="100%" fill="white"/>`;
svg += `<text x="16" y="24" font-size="14">Median wall seconds to check, fastest to slowest run as bars, against workers: spock (blue) and TLC (orange). ${results.machine.cpu}. ${sources.join(", ")}${results.dirty ? " (dirty)" : ""}.</text>`;
specs.forEach((spec, i) => {
  const ox = (i % cols) * W, oy = 40 + Math.floor(i / cols) * H;
  const series = (["spock", "tlc"] as const).map((engine) => ({
    engine,
    pts: workers.flatMap((w) => {
      const p = find(spec, engine, w);
      return p ? [{ w, s: wall(p), lo: fastest(p), hi: slowest(p) }] : [];
    }),
  }));
  // A nice step (1, 2 or 5 times a power of ten) for about four ticks, and the axis to the
  // first tick above the highest point.
  const top = Math.max(...series.flatMap((s) => s.pts.map((p) => p.hi)), 0.001);
  const raw = top / 4;
  const mag = 10 ** Math.floor(Math.log10(raw));
  const step = [1, 2, 5, 10].map((m) => m * mag).find((v) => v >= raw) ?? 10 * mag;
  const max = Math.ceil(top / step) * step;
  const x = (j: number) => ox + M.l + ((W - M.l - M.r) * j) / Math.max(workers.length - 1, 1);
  const y = (s: number) => oy + H - M.b - ((H - M.t - M.b) * s) / max;
  svg += `<text x="${ox + M.l}" y="${oy + 20}" font-size="13" font-weight="bold">${spec}</text>`;
  svg += `<line x1="${ox + M.l}" y1="${y(0)}" x2="${ox + W - M.r}" y2="${y(0)}" stroke="#999"/>`;
  svg += `<line x1="${ox + M.l}" y1="${y(0)}" x2="${ox + M.l}" y2="${oy + M.t}" stroke="#999"/>`;
  const digits = Math.max(0, -Math.floor(Math.log10(step)));
  for (let v = 0; v <= max + step / 2; v += step) {
    svg += `<text x="${ox + M.l - 6}" y="${(y(v) + 4).toFixed(1)}" text-anchor="end">${v.toFixed(digits)}</text>`;
    svg += `<line x1="${ox + M.l}" y1="${y(v).toFixed(1)}" x2="${ox + W - M.r}" y2="${y(v).toFixed(1)}" stroke="#eee"/>`;
  }
  workers.forEach((w, j) => {
    svg += `<text x="${x(j)}" y="${oy + H - M.b + 16}" text-anchor="middle">${w}</text>`;
  });
  svg += `<text x="${ox + (W + M.l) / 2}" y="${oy + H - 8}" text-anchor="middle">workers</text>`;
  for (const { engine, pts } of series) {
    const d = pts.map((p, k) => `${k ? "L" : "M"}${x(workers.indexOf(p.w)).toFixed(1)},${y(p.s).toFixed(1)}`).join(" ");
    svg += `<path d="${d}" fill="none" stroke="${colors[engine]}" stroke-width="2"/>`;
    for (const p of pts) {
      const cx = x(workers.indexOf(p.w)).toFixed(1);
      svg += `<line x1="${cx}" y1="${y(p.lo).toFixed(1)}" x2="${cx}" y2="${y(p.hi).toFixed(1)}" stroke="${colors[engine]}" stroke-width="1.5"/>`;
      svg += `<circle cx="${cx}" cy="${y(p.s).toFixed(1)}" r="3" fill="${colors[engine]}"/>`;
    }
  }
});
svg += `</svg>\n`;
const out = file.replace(/\.json$/, ".svg");
writeFileSync(out, svg);
console.log(`\nwrote ${out}`);
