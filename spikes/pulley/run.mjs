// Runs the spike's wasm build: compile time inside wasm, correctness, and loop speed.
import { readFileSync } from "node:fs";
const bytes = readFileSync(new URL("./target/wasm32-unknown-unknown/release/pulley_spike.wasm", import.meta.url));
const { instance } = await WebAssembly.instantiate(bytes, {});
const ex = instance.exports;
let t = performance.now();
const len = ex.spike_compile_len();
console.log(`compile in wasm: ${(performance.now() - t).toFixed(2)} ms (first, cold), ${len} bytes of Pulley code`);
t = performance.now();
ex.spike_compile_len();
console.log(`compile in wasm: ${(performance.now() - t).toFixed(2)} ms (warm)`);
const n = 10_000_000n;
for (const calls of [0, 1]) {
  t = performance.now();
  const err = ex.spike_run(n, calls);
  const ms = performance.now() - t;
  console.log(`pulley in wasm, host call each iteration: ${!!calls}: error ${err}, ${ms.toFixed(1)} ms, ${(ms * 1e6 / Number(n)).toFixed(1)} ns each`);
}
