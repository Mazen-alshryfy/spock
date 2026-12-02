# Spock White Paper

LaTeX source for *Spock: Statically Typed Temporal Logic of Actions with Native Compilation, Automatic Proofs, and Trace Conformance* (`spock.pdf`, hosted at <https://spock.leostera.dev/paper.pdf>).

## Build

```sh
brew install tectonic
tectonic -X compile spock.tex
```

The source uses standard `article` + `mathpazo` + `inconsolata` + `tikz` + `listings` and compiles cleanly with both `tectonic` and `pdflatex` + `bibtex` for arXiv submission.
