# Spike: Cranelift → Pulley, natively and in wasm32

Can spock keep one lowering (`spock_engine/src/vm/native.rs`, Cranelift IR) and run it where
no code may be generated at run time, as in Cloudflare Workers (`workerd` refuses
`new WebAssembly.Module(bytes)`: "Wasm code generation disallowed by embedder")? Cranelift
0.138 has a portable target, Pulley, and `pulley-interpreter` 51.0.0 runs its bytecode.

`src/lib.rs` builds `demo(ctx, n)`: a loop of `n` iterations that loads a word from host
memory, adds, and optionally calls a Rust host function each iteration. A call to a function
that isn't colocated becomes `call_indirect_host <id>`; the embedder fills the 8-bit id from
the `PulleyCallIndirectHost` relocation, and on `DoneReason::CallIndirectHost` reads the
arguments from `x0..`, runs the host function, writes `x0` and resumes.

```sh
cargo gc run --release                                              # native (pulley64)
cargo gc build --release --lib --target wasm32-unknown-unknown      # wasm (pulley32)
node bench.mjs
```

The wasm build needs rustup's toolchain first on `PATH`: Homebrew's `rustc` has no wasm32 std.

## Results (2026-12-03, Apple M4 Pro, node v26.14.0, release, fat LTO)

| | native (aarch64, pulley64) | wasm32 in node (pulley32) |
|---|---|---|
| builds | yes | yes, unchanged |
| compile `demo` | 1.8 ms | 42 ms cold, 0.5 ms warm |
| loop, no host call | 13.3 ns/iteration | 13.9 ns/iteration (median of 5) |
| loop, host call each iteration | 20.9 ns/iteration | 26.4 ns/iteration |
| `.wasm` size | | 2.76 MB, 608 KB gzip -9 |

Results agree with Rust's in both, and the host saw every call with its arguments. Once V8
tiers the interpreter up, Pulley in wasm runs at native Pulley's speed; a host call costs
~12.5 ns in wasm against ~7.6 natively.

Next: spock's own lowering on Pulley natively against the JIT, on `specs/`.
