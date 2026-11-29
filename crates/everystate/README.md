# everystate

A TLA+ model checker in Rust, which reads `.tla` specs and TLC `.cfg` files and gives TLC's
answers. Spock's oracle (RFD0003) runs it beside TLC, on the TLA+ spec each port in `specs/`
was ported from: its answer is held to TLC's, and spock is held to it where TLC gives none.

Spock links none of it. It is a program the oracle runs, as it runs TLC:

```console
$ cargo gc build --release -p everystate
$ target/release/everystate -json -workers 1 -config Spec.cfg Spec.tla
```

## Where this comes from

Vendored from [mattzcarey/everystate](https://github.com/mattzcarey/everystate) (MIT, Copyright
(c) 2026 Matt Carey), version 0.4.1, as of commit `875466d` ("Benchmark against tla-ts and Java
TLC: README section and full tables in BENCHMARK.md", 2026-11-28). `src/`, `lib/` (the
standard and community modules it builds in) and `LICENSE` are upstream's, unchanged. Changes:

- Only `src/`, `lib/` and `LICENSE` are vendored: not the benchmarks, tests, examples, scripts,
  skills, the npm package or the WebAssembly build.
- `Cargo.toml` is rewritten for the workspace: it builds an `rlib` and the `everystate` binary,
  not upstream's `cdylib`; it takes `mimalloc` from the workspace's dependencies; it allows
  rustc's and clippy's lints, which are upstream's business; and upstream's release profile
  gives way to the workspace's.
- `rustfmt.toml` turns rustfmt off here, since upstream doesn't format with it.
