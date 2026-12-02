// See p2ac_opaque_struct_unobserved.spock. Writes a trace whose p is a class instance with
// private fields: JSON.stringify writes {} and vitest-spock's validateTraceLine lets it through.
const { createTrace } = await import(process.env.VITEST_SPOCK ?? "vitest-spock/node");
class P {
  #a; #b;
  constructor(a, b) { this.#a = a; this.#b = b; }
  get a() { return this.#a; }
  get b() { return this.#b; }
}
const t = createTrace({ x: 0, p: { a: 0, b: 0 } });
t.step("State::set", [2], { x: 2, p: new P(3, 3) }); // the bug: the spec's set(2) gives p = (2, 2)
process.stdout.write(t.toNdjson());
