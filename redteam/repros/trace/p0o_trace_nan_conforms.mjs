// P0-O (see p0o_trace_nan_conforms.spock): vitest-spock's trace recorder writes NaN as null
// and drops undefined fields, and spock trace reads both as "unknown".
// Run it where vitest and vitest-spock are installed, or point VITEST_SPOCK at the package's
// dist/trace.js (dist/index.js imports vitest):
//   VITEST_SPOCK=<vitest-spock>/dist/trace.js node p0o_trace_nan_conforms.mjs > t.jsonl
//   spock trace p0o_trace_nan_conforms.spock t.jsonl      # m: ok (expected: an error)
const { createTrace } = await import(process.env.VITEST_SPOCK ?? "vitest-spock");
const app = { x: 0, y: 0 };
const t = createTrace({ ...app });
app.x = app.z + 1;                     // bug: z is undefined, so x is NaN
t.step("State::inc", { ...app });      // {"action":"State::inc","state":{"x":null,"y":0}}
app.x = app.missing;                   // bug: x is undefined
t.step("State::inc", { ...app });      // {"action":"State::inc","state":{"y":0}}
app.x = 1 / 0;                         // Infinity
t.step("State::inc", { ...app });      // {"action":"State::inc","state":{"x":null,"y":0}}
process.stdout.write(t.toNdjson());
