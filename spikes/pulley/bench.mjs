// Steady-state loop speed of the spike's wasm build: each mode 5 times after a warm-up.
import { readFileSync } from "node:fs";
const bytes = readFileSync(new URL("./target/wasm32-unknown-unknown/release/pulley_spike.wasm", import.meta.url));
const { instance } = await WebAssembly.instantiate(bytes, {});
const ex = instance.exports;
const n = 10_000_000n;
ex.spike_run(n, 0); ex.spike_run(n, 1);
for (const calls of [0, 1]) {
  const ns = [];
  for (let k = 0; k < 5; k++) {
    const t = performance.now();
    if (ex.spike_run(n, calls) !== 0n) throw new Error("wrong result");
    ns.push((performance.now() - t) * 1e6 / Number(n));
  }
  ns.sort((a, b) => a - b);
  console.log(`host call each iteration: ${!!calls}: median ${ns[2].toFixed(1)} ns/iteration (min ${ns[0].toFixed(1)}, max ${ns[4].toFixed(1)})`);
}
