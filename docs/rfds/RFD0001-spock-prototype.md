# RFD0001 - Spock: a model checker 100x faster than TLC

- Feature Name: `spock-prototype`
- Status: Draft
- Author: Leo Ostera
- Start Date: 2026-11-26
- Updated: 2026-11-28

## Summary

Spock is a model checker with TLA+'s semantics and a syntax of its own.
`spock import` translates a TLA+ spec and its TLC config into `.spock` files
that mean the same thing. `spock check` answers the questions TLC answers
(does every reachable state satisfy the invariants, is there a deadlock, what
is the shortest behavior that breaks a property) 100x faster. The prototype
covers safety checking of the TLA+ subset that the `tlaplus/Examples` corpus
uses. It is measured against TLC on that corpus, imported: the same
distinct-state counts, the same verdicts, and the same counterexample lengths,
in a hundredth of the time.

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

- **Every corpus spec imports.** `spock import` reads unmodified `.tla` and
  `.cfg` files and writes `.spock` files with the same meaning, so any spec
  that TLC checks can be checked by spock, and benchmarks compare the same
  specs.
- **No external tools.** Spock parses TLA+ itself. Importing and checking
  need no Java, SANY or TLC.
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
- Checking `.tla` files directly. A TLA+ spec is imported once, and the
  `.spock` files are what spock checks.
- Reproducing TLC's error message texts.

## Guide-level explanation

```console
$ spock import specifications/transaction_commit/PaxosCommit.tla
Wrote PaxosCommit.spock, from PaxosCommit.tla and PaxosCommit.cfg.
$ spock check PaxosCommit.spock
Model PaxosCommit: 3 constants, 3 variables, 1 invariant
Checked 1,321,761 distinct states (16,959,159 generated), depth 28, in <elapsed>.
No invariant violated, no deadlock.
```

(The counts are TLC's, from the corpus manifest. The time is the thing to
measure.)

`spock import Spec.tla` reads `Spec.cfg` unless `--config` says otherwise.
It translates every module the spec extends or instantiates, except the
standard modules, which spock builds in.

`spock check` exits with TLC's codes: 0 for success, 10 for a failed assumption, 11 for a
deadlock, 12 for a violated invariant, 13 for a violated property, and 150 or
more for errors in the spec or config. TLC gives a violated property the code
it gives liveness violations, even when the property is `[][A]_v` or a state
predicate (`EC.errorConstantToExitStatus`), and spock does the same. A violation prints the shortest behavior that reaches it, state by
state, with the action that took each step.

`--workers N` sets the number of threads (all cores by default). `--engine
interp` uses the reference interpreter instead of the compiled engine.

## Reference-level explanation

### Pipeline

1. **TLA+ syntax** (`spock_syntax`), for `spock import` only. A lexer that
   keeps each token's line and column, and a Pratt parser with TLA+'s
   precedence ranges. Aligned `/\` and `\/` lists are parsed with the offside
   rule: a token at or left of a bullet's column ends that bullet's item. The
   `.cfg` parser follows TLC's `ModelConfig.parse`. Together they parse all
   678 `.tla` and `.cfg` files in the corpus.
2. **Spock syntax** (`spock_syntax`). The `.spock` parser and printer, which
   RFD0003 will specify. Both syntaxes parse to one syntax tree.
   `spock import` prints a TLA+ module's tree as `.spock`, so the output keeps
   the module's definitions and names. `spock check` lowers a tree to the IR.
   During development the same lowering runs on trees parsed from TLA+, which
   checks the engine against TLC before the `.spock` parser exists.
3. **Modules** (`spock_eval`). `EXTENDS` and `INSTANCE` find a module where
   TLC does: in the spec's directory, then among the standard modules, then in
   the spec's own file, which may hold more modules after the spec's
   (`MonolithSpecExtractor.module`). `Naturals`, `Integers`, `Sequences`,
   `FiniteSets` and `TLC` are built in. `Bags` is TLC's TLA+ source, whose
   values TLC's Java overrides share. Names are resolved into an IR with
   variables, constants, bound variables and operators already told apart.
4. **Model** (`spock_eval`). The `.cfg` binds constants (values, model values,
   `<-` substitutions) and names `Init`, `Next` (or `SPECIFICATION`),
   invariants, constraints and the deadlock check.
5. **Engine.** Two engines implement one interface (initial states, successors
   of a state, invariants of a state, a state's canonical bytes):
   - `interp`: the reference interpreter over canonical values. It is the
     oracle for everything else and runs every spec spock parses. Arguments
     are passed by name, as TLC passes `LazyValue`s. A value is remembered
     only while the states it read stay the same: each pair of states gets a
     fresh number, and nothing that read a state still being built is
     remembered (`LazyValue.getCachedValue`). Strings and model values are
     interned and never freed, as TLC's `UniqueString`s are, so copying one
     costs nothing and workers don't contend on reference counts.
   - `compiled`: values as machine words, states laid out from the spec's
     types, and actions compiled to code. RFD0004 specifies it.
6. **Explorer** (`spock_check`). A parallel breadth-first search over levels.
   States are stored, not just fingerprinted: deduplication compares the
   states themselves, so spock has no fingerprint collisions. Parent links give
   the shortest counterexample. Invariants are checked on new states, a state
   with no successors is a deadlock (when checked), and state constraints prune
   successors the way TLC does (`tlc2/tool/Worker.java`, `addElement`).

### Semantics that must match TLC

- Successors are generated as TLC generates them (`Tool.getNextStates`): `/\`
  left to right, `\/` and `\E` branch, `x' = e` assigns an unassigned `x'` and
  tests an assigned one, `x' \in S` and `x' \subseteq S` branch, `UNCHANGED`
  assigns, an operator's body is walked in place, and anything else is a guard.
  `\A x \in S : A` is the conjunction of `A` over `S`, walked in TLC's order:
  the first element, then the last back to the second. A constant definition
  is a value, not walked, because TLC evaluates constant definitions before
  checking. Initial states are found the same way (`Tool.getInitStates`).
- `f[e]` in an action walks the body of `f` at `e`, as part of the action,
  when TLC hasn't built `f` yet. TLC walks into a function that is still a
  `FcnLambdaValue` without its `fcnRcd` (`Tool.getNextStates`, `OPCODE_fa`).
  A step keeps every function it defines lazy (`EvalControl.KeepLazy`).
  Initial states and constant definitions build a function unless it is
  recursive or a domain isn't an enumerated set or an interval
  (`OPCODE_nrfs`, `Reducible`). So `LET SA[b \in Ballot] == … IN SA[b]` in
  VoteProof counts one state for each way `SA[b]` holds, while a function
  stored in a variable is one test.
- Once every variable is assigned, the rest of the action is evaluated as one
  guard, so a later `\/` or `\E` no longer branches
  (`Tool.getNextStatesAllAssigned`). This changes no state, but it changes the
  generated count, so spock does it too.
- When an action takes a step, a variable it didn't assign keeps its value
  (implicit `UNCHANGED`). TLA+ leaves such a variable unconstrained and TLC
  rejects the step, so the two agree on every spec TLC checks. Only the steps
  a model takes are framed this way: an action inside a property, as in
  `[][A]_v` or a refinement, constrains only what it mentions, as in TLA+.
- "States generated" counts every successor and every initial state,
  duplicates included, as TLC's `Worker.addElement` and `DoInitFunctor` do.
  A step that violates a property's `[][A]_v` still counts its state: TLC
  adds the state before it checks implied actions, and checks invariants
  first.
- A state that fails a state or action constraint isn't explored or counted
  as distinct, but its invariants are still checked. A property's `[][A]_v`
  is checked on every step, to a new state or not.
- The depth is the number of breadth-first levels, the initial states
  included. This is the depth TLC reports with one worker. With several
  workers, TLC's depth is an estimate taken from whichever trace record came
  last (`TLCTrace.getLevel`), and the corpus manifests were recorded that way:
  where a manifest's depth differs from spock's, the conformance suite checks
  the model with one-worker TLC.
- Membership in a set that can't be enumerated is still decided, as TLC
  decides it lazily: `N \in Nat \ {0}`, `x \in {n \in Nat : n > 0}`,
  `f \in [S -> {n \in Nat : n > 0}]`, and `r \in UNION {[D -> Int]}`
  (`UnionValue.member`).
- With `SYMMETRY`, a state is looked up by its least permutation under the
  group of the model-value permutations the set names, closed under
  composition (`MVPerms.permutationSubgroup`). States are compared variable
  by variable, as `TLCStateMut.fingerPrint` compares them. With `VIEW`, a
  state is looked up by the view's value. Spock stores the first state it
  finds in each class, so traces show real states.
- A `.cfg` substitution `Op <- Def` replaces `Op` wherever the spec uses it.
  For a built-in such as `Seq`, that includes every module, instances
  included, because TLC replaces the definition itself.
- A named `THEOREM` or `ASSUME` is a definition of its statement, as in SANY.
  The statement is kept when it is an expression, and a sequent is not.
- A `.cfg` binding for a name the spec doesn't declare is ignored.

### Known divergence: `CHOOSE` over strings and model values

TLC orders strings and model values by when it first interned their spelling
(`UniqueString.compareTo` returns `this.tok - uniqueString.tok`), not
alphabetically. Spock orders them alphabetically. Where a `CHOOSE` has several
witnesses, spock and TLC may pick different ones. Every spec in the corpus that
depends on this is listed in the conformance suite's expected failures, with
the reason.

### Known divergence: integers

TLC's integers are 32-bit: `IntValue.val` is an `int` (`IntValue.java:48`),
and `Naturals.Plus` and the other operators raise `TLC_MODULE_OVERFLOW` when a
result doesn't fit (`Naturals.java:54–61`). Spock's are 64-bit, with the same
error past 64 bits. So spock checks a spec whose values pass 2^31, where TLC
reports an overflow. No corpus model does this. Spock should follow TLC.

### Known divergence: TLC ignores `EXCEPT` when it walks into a function

When TLC walks into a function it hasn't built, it binds the argument and
walks the body, without the function's `EXCEPT`s (`Tool.getFcnContext`). So
TLC takes this step, though its conjunct is `FALSE`:

```tla
Next == x < 2 /\ [[k \in 0..2 |-> k = k] EXCEPT ![x] = FALSE][x] /\ x' = x + 1
```

TLC reports 3 distinct states where the spec allows 1. Spock tests the value,
as TLA+ defines it. This is a TLC bug, and no corpus model depends on it.

### Invariants

- Every counterexample spock prints is a behavior of the spec: the reference
  interpreter replays it in the tests.
- For a model both engines support, both report the same counts and verdict
  (differential tests).
- A supported model in the corpus reports TLC's verdict, distinct and
  generated counts, and depth (conformance tests:
  `cargo gc run --release -p spock_check --example conformance`). TLC runs
  the way the corpus's CI runs it: the rolling `tla2tools.jar`, then
  `CommunityModules-deps.jar`, then tlapm's `library/` on the class path
  (`--tlc`, `--community-modules`, `--tlapm-library`). A model that TLC finds
  a liveness violation in is unsupported, because spock doesn't check
  liveness yet.
- Importing keeps the meaning: a corpus module's tree printed as `.spock`
  parses back to the same tree, so a model lowered straight from TLA+ and one
  lowered through `.spock` report the same counts and verdict (round-trip
  tests).

### Rollout and validation

1. Slice 1: syntax, the interpreter engine, the parallel explorer, and the
   conformance suite on the corpus models it supports.
2. Slice 2: the compiled engine (RFD0004), differential tests against
   `interp`, and the benchmark against TLC.
3. Slice 3: the cache (RFD0002).

## Drawbacks

- Two engines double the semantics to keep right. The interpreter is the
  price of having an oracle. Without it, nothing tells a fast wrong answer
  from a fast right one.
- Storing states takes more memory than storing 8-byte fingerprints. Compiled
  states are a few words, and exactness is worth it, but a model with billions
  of states needs a disk tier the prototype doesn't have.

## Rationale and alternatives

- **Our own syntax, with TLA+ imported** (decided by Leo, 2026-11-28). This
  RFD first kept TLA+ as spock's input so the corpus and the apples-to-apples
  benchmark stayed usable. Translating keeps both, as an import preserves
  meaning and the conformance suite checks that it does. TLA+'s layout-
  sensitive `/\` lists, backslash operators and corner cases (`Init!1`,
  labels, `B1 (+) B2 ==`) then stay out of the language people write.
- **Our own TLA+ parser, not SANY's XML export** (decided by Leo,
  2026-11-28). SANY resolves names and levels already, but importing a spec
  would then need Java and `tla2tools.jar`. Spock has no external
  dependencies.
- **The `.spock` syntax is our own** (Leo, 2026-11-28, option (b) of three).
  Types are sets, so `var rmState: RM -> RMState` is the type invariant.
  `all` and `any` blocks replace `/\` and `\/` lists and quantifiers. There
  are no layout rules and no backslash operators, and models are declared in
  the file instead of a `.cfg`. The other options were Quint's syntax (a),
  and TLA+ without the layout rule and the backslash operators (c), which
  keeps TLA+'s other corner cases.
- **Implicit `UNCHANGED`** (Leo, 2026-11-28), as described under Semantics.
- **The compiled engine before the cache** (Leo, 2026-11-28: "we want spock
  to be stupid fast -- like i'm talking multicore integer-core engine JIT
  fast"). RFD0004 is that engine.
- **One syntax tree for both syntaxes**, not TLA+ lowered to the IR and the
  IR printed as `.spock`. The import then keeps the spec's definitions and
  names, and there is one lowering to keep right.
- **The name** is spock (Leo, 2026-11-28). It was first called speck.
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

- Should spock's alphabetical order for strings be the documented semantics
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
