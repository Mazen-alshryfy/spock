# Spock Papers

Two companion arXiv-style LaTeX preprints:

1. **`typed-tla.tex` → `typed-tla.pdf`** (<https://spock.leostera.dev/typed-tla.pdf>)
   *Typed Temporal Logic of Actions* — pure formal theory (syntax, static typing rules, canonical total order and deterministic choice, big-step partial operational semantics, type soundness, stuttering invariance, $\mathsf{wd}$-INV inductive proof calculus, total-map/interval static discharge, EPR fragment, integer-model refinement, and sound & complete frontier trace refinement; mechanized in Lean 4 under `formal/TypedTLA/`).

2. **`spock.tex` → `spock.pdf`** (<https://spock.leostera.dev/paper.pdf>)
   *Spock: Statically Typed Temporal Logic of Actions with Native Compilation, Automatic Proofs, and Trace Conformance* — companion systems & evaluation paper (Cranelift JIT exact-state engine, pure-Rust EPR + Z3/cvc5 prover, Rust/TypeScript trace collectors, 179/179 TLC oracle parity, benchmarks, and 15-round adversarial differential verification).

## Build

```sh
brew install tectonic
tectonic -X compile typed-tla.tex
tectonic -X compile spock.tex
```

Both documents use standard `article` + `mathpazo` + `inconsolata` and compile cleanly with `tectonic` or `pdflatex` + `bibtex`.
