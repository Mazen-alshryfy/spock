# RFD0001 - Speck: a TLA+ model checker 100x faster than TLC

- Feature Name: `speck-prototype`
- Status: Draft
- Author: Leo Ostera
- Start Date: 2026-11-26
- Updated: 2026-11-26

## Summary

Speck is a model checker that reads the same `.tla` and `.cfg` files as TLC
and answers the same questions (does every reachable state satisfy the
invariants, is there a deadlock, what is the shortest behavior that breaks a
property) 100x faster. The prototype covers safety checking of the TLA+ subset
that the `tlaplus/Examples` corpus uses. It is measured against TLC on that
corpus: the same distinct-state counts, the same verdicts, and the same
counterexample lengths, in a hundredth of the time.

## Motivation

TLC is the tool everyone uses to check TLA+ specs, and it is slow in ways that
come from its architecture, not from the problem:

- It interprets the spec by walking its syntax tree, with every value a boxed
  Java object (`tlc2.value.impl.*`), so each generated state allocates.
- It fingerprints a state by serializing its values into an `FP64` hash
  (`tlc2/util/FP64.java`), on every successor, seen or not.
- Its state queue and fingerprint set spill to disk, and its liveness checking
  runs as a separate pass.

People feel this as specs they stop checking: models get smaller than the bugs
they are meant to find, CI runs time out, and nobody re-runs a 40-minute check
after a one-line edit. RFD0002 covers the second half of that problem: never
re-running a check whose inputs didn't change.

## Goals

- **Same inputs.** Read unmodified `.tla` and `.cfg` files, so any spec that
  TLC checks can be checked by speck, and benchmarks compare the same files.
- **Same answers.** For every supported model, match TLC's distinct-state
  count, search depth, verdict and counterexample length. The
  `tlaplus/Examples` manifests record TLC's numbers for 128 models; they are
  the conformance suite.
- **100x faster** than TLC on large models, on the same machine with the same
  number of workers (`leo-code-bench` rules: absolute numbers, named baseline,
  raw data committed).
- **Never redo unchanged work** (RFD0002).

## Non-goals

- Liveness and other temporal properties beyond `[]P`. The prototype reports
  them as unsupported, it does not ignore them silently.
- Proofs (TLAPS), PlusCal translation (the `.tla` already contains TLC's
  translation), symbolic engines (Apalache's job), distributed checking.
- A new surface syntax. TLA++ language changes come after the engine proves
  the speedups on the existing language.
- Reproducing TLC's error message texts.

## Guide-level explanation

```console
$ speck check specifications/transaction_commit/PaxosCommit.tla
Model PaxosCommit.cfg: 3 constants, 3 variables, 1 invariant
Checked 1,321,761 distinct states (16,959,159 generated), depth 28, in <elapsed>.
No invariant violated, no deadlock.
```

(The counts are TLC's, from the corpus manifest. The time is the thing to
measure.)

`speck check Spec.tla` reads `Spec.cfg` unless `--config` says otherwise. It
exits with TLC's codes: 0 for success, 10 for a failed assumption, 11 for a
deadlock, 12 for a safety violation, and 150 or more for errors in the spec or
config. A violation prints the shortest behavior that reaches it, state by
state, with the action that took each step.

`--workers N` sets the number of threads (all cores by default). `--engine
interp` uses the reference interpreter instead of the compiled engine.

## Reference-level explanation

### Pipeline

1. **Syntax** (`speck_syntax`). A lexer that keeps each token's line and
   column, and a Pratt parser with TLA+'s precedence ranges. Aligned `/\` and
   `\/` lists are parsed with the offside rule: a token at or left of a
   bullet's column ends that bullet's item. The `.cfg` parser lives here too.
2. **Modules** (`speck_eval`). `EXTENDS` and `INSTANCE` are resolved from the
   spec's directory. Standard modules (`Naturals`, `Integers`, `Sequences`,
   `FiniteSets`, `TLC`) are built in. Names are resolved into an IR with
   variables, constants, bound variables and operators already told apart.
3. **Model** (`speck_eval`). The `.cfg` binds constants (values, model values,
   `<-` substitutions) and names `Init`, `Next` (or `SPECIFICATION`),
   invariants, constraints and the deadlock check.
4. **Engine.** Two engines implement one interface (initial states, successors
   of a state, invariants of a state, a state's canonical bytes):
   - `interp`: the reference interpreter over canonical values. It is the
     oracle for everything else and runs every spec speck parses.
   - `compiled` (second slice): representations derived from the spec's type
     invariant, and code generated for them.
5. **Explorer** (`speck_check`). A parallel breadth-first search over levels.
   States are stored, not just fingerprinted: deduplication compares the
   states themselves, so speck has no fingerprint collisions. Parent links give
   the shortest counterexample. Invariants are checked on new states, a state
   with no successors is a deadlock (when checked), and state constraints prune
   successors the way TLC does (`tlc2/tool/Worker.java`, `addElement`).

### Semantics that must match TLC

- Successors are generated as TLC generates them: `/\` left to right, `\/` and
  `\E` branch, `x' = e` assigns an unassigned `x'` and tests an assigned one,
  `x' \in S` branches, `UNCHANGED` assigns, and anything else is a guard. A
  successor that leaves a variable unassigned is an error.
- "States generated" counts every successor, duplicates included, as TLC's
  `Worker.addElement` does, plus the initial states.
- The depth is the number of breadth-first levels, the initial states
  included.

### Known divergence: `CHOOSE` over strings and model values

TLC orders strings and model values by when it first interned their spelling
(`UniqueString.compareTo` returns `this.tok - uniqueString.tok`), not
alphabetically. Speck orders them alphabetically. Where a `CHOOSE` has several
witnesses, speck and TLC may pick different ones. Every spec in the corpus that
depends on this is listed in the conformance suite's expected failures, with
the reason.

### Invariants

- Every counterexample speck prints is a behavior of the spec: the reference
  interpreter replays it in the tests.
- For a model both engines support, both report the same counts and verdict
  (differential tests).
- A supported model in the corpus reports TLC's distinct-state count and depth
  (conformance tests).

### Rollout and validation

1. Slice 1: syntax, the interpreter engine, the parallel explorer, and the
   conformance suite on the corpus models it supports.
2. Slice 2: the cache (RFD0002).
3. Slice 3: the compiled engine, differential tests against `interp`, and the
   benchmark against TLC.

## Drawbacks

- Two engines double the semantics to keep right. The interpreter is the
  price of having an oracle. Without it, nothing tells a fast wrong answer
  from a fast right one.
- Storing states takes more memory than storing 8-byte fingerprints. Compiled
  states are a few words, and exactness is worth it, but a model with billions
  of states needs a disk tier the prototype doesn't have.

## Rationale and alternatives

- **New syntax first (Quint-like):** rejected for the prototype. It would lose
  the corpus and the apples-to-apples benchmark, which are the two things that
  make the speed claim checkable.
- **Speed up TLC itself:** its value representation and evaluator are spread
  across hundreds of classes, and its users depend on its plugin and override
  interfaces. A new engine can choose representations freely.
- **Symbolic checking (Apalache):** answers bounded questions with an SMT
  solver. It complements explicit-state search rather than replacing it.

## Prior art

- **TLC** (`tlaplus/tlaplus`): the semantics and the numbers to match.
- **SPIN**: generates a C verifier per model. The model-specific code is what
  makes it fast.
- **LTSmin**: a language-independent interface to successors (PINS), and
  lock-free multi-core hash tables for state sets.
- **Stateright**: a Rust model checker for actor systems that stores states and
  checks them in parallel.

## Unresolved questions

### Before acceptance

- Should speck's alphabetical order for strings be the documented semantics
  of TLA++, given TLA+ leaves `CHOOSE` unspecified?

### During implementation

- Which community modules (`Functions`, `SequencesExt`, `FiniteSetsExt`)
  to build in, by how many corpus models need them.

### Out of scope

- Liveness checking, symmetry reduction beyond TLC's, partial-order reduction.

## Future possibilities

Types from `TypeOK` drive the compiled engine's state layouts. The same
analysis is a first step toward TLA++'s optional types. Partial-order and
symmetry reduction can follow once the engine is fast and exact.
