// P3: vitest-spock's defaultRecordMapper (adapters.ts), behind captureConsole and the log, OTel and
// Workers Tail adapters, drops state fields of flat records (no nested `state`) whose names it
// takes for logger metadata, and such a field reads as unknown on that line, so spock trace
// matches whatever value the implementation had.
//   0.10.0: drops `time`, `ts`, `level`, `event`, `service`, `target`, `logger`, `msg`,
//           `message`, `pid`, `hostname` whatever their value, and skips records nested under
//           `spock` (the convention spock_trace's Rust adapters accept, event.rs extract_raw_json).
//   608a0ec: keeps `time: 3` and unwraps `spock`, but still drops any string value under
//           `target`, `service`, `hostname`, `logger`, `msg`, `message`, a level-like string
//           under `level` (case-insensitive), and anything under `event`, `action`, `args` or
//           `arg`. Atoms and unit variants are JSON strings in spock traces, so
//           { action: "State::send", target: "n1" } loses `target`, and a `level: Info` field
//           of a variant type is dropped.
// Prints each mapping; exits 1 while any state field is dropped.
//   VS_ADAPTERS=<vitest-spock>/dist/adapters.js node p3_vitest_mapper_drops_fields.mjs
//   (or VS_ADAPTERS=<vitest-spock>/src/adapters.ts bun p3_vitest_mapper_drops_fields.mjs)
const { defaultRecordMapper } = await import(process.env.VS_ADAPTERS ?? "vitest-spock");
const cases = [
  [{ action: "State::tick", time: 3, x: 1 }, { time: 3, x: 1 }],
  [{ spock: { action: "State::tick", state: { time: 3, x: 1 } } }, { time: 3, x: 1 }],
  [{ action: "State::send", target: "n1", x: 1 }, { target: "n1", x: 1 }],
  [{ action: "State::log", level: "Info", x: 1 }, { level: "Info", x: 1 }],
  [{ action: "State::deliver", message: "Ping", x: 1 }, { message: "Ping", x: 1 }],
  [{ action: "State::route", service: "auth", x: 1 }, { service: "auth", x: 1 }],
];
let bad = 0;
for (const [record, want] of cases) {
  const got = defaultRecordMapper(record);
  const ok = got !== null && JSON.stringify(got.state) === JSON.stringify(want);
  if (!ok) bad += 1;
  console.log(ok ? "kept   " : "DROPPED", JSON.stringify(record), "->", JSON.stringify(got));
}
process.exit(bad ? 1 : 0);
