// Draws a run of bench/run.ts: one chart per model, wall seconds against workers, spock, its
// baseline if the run has one, and TLC on the same linear axes from zero, each point the
// median with a bar from the fastest to the slowest run. Prints a table of the medians and
// ranges, with parity.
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
  engine: "spock" | "baseline" | "tlc";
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

// Parity: spock's answer against TLC's with one worker, whose depth is exact, and against the
// baseline's, which a change to the engine must not alter.
const answerOf = (spec: string, engine: string) =>
  points.find((p) => p.spock === spec && p.engine === engine)?.runs[0]?.answer;
const same = (a: Answer, b: Answer) =>
  a.kind === b.kind && a.distinct === b.distinct && a.depth === b.depth;
const parity = (spec: string): string => {
  const tlc = find(spec, "tlc", 1)?.runs[0]?.answer;
  const spock = answerOf(spec, "spock");
  const baseline = answerOf(spec, "baseline");
  if (!spock) return "n/a";
  const show = (a: Answer) => `${a.kind} ${a.distinct}/${a.depth}`;
  const notes = [];
  if (tlc) notes.push(same(spock, tlc) ? "same as TLC" : `DIFFERS from TLC (${show(tlc)})`);
  if (baseline) notes.push(same(spock, baseline) ? "same as baseline" : `DIFFERS from baseline (${show(baseline)})`);
  return notes.length ? notes.join(", ") : "n/a";
};

// The table.
const fmt = (s: number | undefined) => (s === undefined ? "" : s < 10 ? s.toFixed(2) : s.toFixed(1));
const cell = (p: Point | undefined) =>
  p ? `${fmt(wall(p))} (${fmt(fastest(p))}–${fmt(slowest(p))})` : "";
console.log(`Median wall seconds, with the fastest and slowest runs in parentheses. From ${sources.join(" and ")}.\n`);
const hasBaseline = points.some((p) => p.engine === "baseline");
const baselineCommit = (results.baseline?.commit ?? "").slice(0, 7);
const baseCols = hasBaseline ? ` baseline ${baselineCommit} (s) | baseline / spock |` : "";
console.log(`| spec | answer | workers | spock (s) |${baseCols} TLC (s) | TLC / spock | parity |`);
console.log(`|---|---|---|---|${hasBaseline ? "---|---|" : ""}---|---|---|`);
for (const spec of specs) {
  const a = points.find((p) => p.spock === spec)?.runs[0]?.answer;
  for (const w of workers) {
    const s = find(spec, "spock", w);
    const b = find(spec, "baseline", w);
    const t = find(spec, "tlc", w);
    const ratio = (x: Point | undefined) => (s && x ? `${(wall(x) / wall(s)).toFixed(2)}x` : "");
    const answer = a ? `${a.kind}, ${a.distinct?.toLocaleString("en")} states, depth ${a.depth}` : "";
    const base = hasBaseline ? ` ${cell(b)} | ${ratio(b)} |` : "";
    console.log(`| ${spec} | ${w === workers[0] ? answer : ""} | ${w} | ${cell(s)} |${base} ${cell(t)} | ${ratio(t)} | ${w === workers[0] ? parity(spec) : ""} |`);
  }
}

// The charts: one per spec, in a grid.
const W = 420, H = 300, M = { l: 56, r: 16, t: 36, b: 44 };
const cols = 2;
const rows = Math.ceil(specs.length / cols);
const colors = { spock: "#2563eb", baseline: "#9ca3af", tlc: "#ea580c" };
const HEAD = 56;
let svg = `<svg xmlns="http://www.w3.org/2000/svg" width="${W * cols}" height="${H * rows + HEAD}" font-family="sans-serif" font-size="12">`;
svg += `<rect width="100%" height="100%" fill="white"/>`;
const legend = hasBaseline
  ? `spock (blue), spock at ${baselineCommit} (gray) and TLC (orange)`
  : "spock (blue) and TLC (orange)";
svg += `<text x="16" y="22" font-size="14">Median wall seconds to check against workers, with bars from the fastest to the slowest run.</text>`;
svg += `<text x="16" y="42" font-size="12" fill="#555">${legend}. ${results.machine.cpu}. ${sources.join(", ")}${results.dirty ? " (dirty)" : ""}.</text>`;
specs.forEach((spec, i) => {
  const ox = (i % cols) * W, oy = HEAD + Math.floor(i / cols) * H;
  // The baseline first, so spock is drawn over it where the two agree.
  const series = (["baseline", "spock", "tlc"] as const).map((engine) => ({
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
