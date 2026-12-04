# Spock Papers

Two companion single-column LaTeX papers:

1. **`typed-tla.tex` → `typed-tla.pdf`** (<https://spock.leostera.dev/typed-tla.pdf>)
   *Typed Temporal Logic of Actions* — formal foundations (syntax, static typing rules, canonical total order and deterministic short-circuiting `choose`, big-step partial operational semantics, type soundness, stuttering invariance across $\Box/\Diamond/\leadsto/\mathsf{WF}/\mathsf{SF}$, $\mathsf{wd}$-INV inductive proof calculus, total-map/interval static discharge, EPR fragment, $\mathcal{M}_{\mathbb{Z}}$ vs. $\mathcal{M}_{\mathbb{I}_{64}}$ refinement, and sound & complete action-labeled frontier trace refinement; core meta-theory mechanized in 2,875 lines of pure Lean 4 under `formal/TypedTLA/`).

2. **`spock.tex` → `spock.pdf`** (<https://spock.leostera.dev/paper.pdf>)
   *Spock: Statically Typed Temporal Logic of Actions with Native Compilation, Automatic Proofs, and Trace Conformance* — companion systems & tutorial paper (language ergonomics, Cranelift JIT exact-state engine, pure-Rust EPR/CDCL/RUP + Z3/cvc5 prover, Rust/TypeScript trace collectors, oracle parity, benchmarks, and 16 rounds of independent adversarial differential auditing).

## Citing this work

If you use Spock, Typed TLA, or the Lean 4 mechanization in research, talks, benchmarks, or derivative tools, please cite the relevant paper below (also available via GitHub's **Cite this repository** button in [`CITATION.cff`](../CITATION.cff)):

```bibtex
@misc{ostera2026spock,
  author       = {Leandro Ostera},
  title        = {Spock: Statically Typed Temporal Logic of Actions with Native Compilation, Automatic Proofs, and Trace Conformance},
  howpublished = {Technical Report, \url{https://spock.leostera.dev/paper.pdf}},
  year         = {2026}
}

@misc{ostera2026typedtla,
  author       = {Leandro Ostera},
  title        = {Typed Temporal Logic of Actions},
  howpublished = {Technical Report, \url{https://spock.leostera.dev/typed-tla.pdf}},
  year         = {2026}
}
```

## Build

```sh
brew install tectonic
tectonic -X compile typed-tla.tex
tectonic -X compile spock.tex
```

Both documents use standard `article` + `mathpazo` + `inconsolata` and compile cleanly with `tectonic` or `pdflatex` + `bibtex`.
