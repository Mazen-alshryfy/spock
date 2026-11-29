# RFD0004 - The compiled engine

- Feature Name: `compiled-engine`
- Status: Draft
- Author: Leo Ostera
- Start Date: 2026-11-28
- Updated: 2026-11-29

## Summary

Spock's interpreter gets TLC's answers, but it is slower than TLC. This RFD
proposes the engine that makes spock fast:

- Every value is a machine word.
- A state is a short array of words, laid out from the spec's types.
- `Init`, `Next`, the invariants and the constraints compile to code.
- Every core shares one lock-free set of the states seen so far.

It gives TLC's answers: the verdict, the distinct states, the depth, and the
length of the shortest counterexample. The interpreter stays the oracle that
checks it.

A hand-compiled MCLamportMutex shows the ceiling. It finds TLC's counts in
0.157 s on one core and 0.030 s on eight. TLC takes 12.9 s and 3.7 s.

## Motivation

Leo set the direction on 2026-11-28: "we want spock to be stupid fast --
like i'm talking multicore integer-core engine JIT fast". RFD0001 promises
100x TLC.

Today the interpreter gets TLC's answers on every corpus model it loads. In the
list of models TLC checks in 60 s or less, 135 of 161 pass and none fail. But it
is slower than TLC. These are wall seconds, one run each, at `87ce795`, with the
same counts:

| Model | spock, 1 worker | TLC, 1 | spock, 12 | TLC, 12 |
|---|---|---|---|---|
| MCBakery | 14.8 | 8.2 | 10.4 | 5.4 |
| MCLamportMutex | 20.9 | 12.9 | 9.5 | 3.7 |
| MultiPaxos_MC_small | 30.9 | 20.3 | 7.6 | 3.9 |
| VoteProof | 9.8 | 9.0 | 2.9 | 2.2 |
| GameOfLife | 14.7 | 9.1 | 2.4 | 2.3 |
| Paxos/MCPaxos | 0.04 | 0.58 | 0.01 | 0.60 |

Profiles show where the interpreter's time goes:

- **About 25%** is allocating and freeing values.
- **About 20%** is `Value::cmp`, comparing tuples to decide set membership.
- **Initial states are found on one thread.** All 655,200 of MCBakery's states
  are initial.

These costs come from representing a value as a tree of reference-counted
nodes. Each new state allocates, and each equality test walks two trees.

Two measurements show what a different representation reaches. Both programs
are in `crates/spock_engine/bench/`, next to their raw data.

- **The seen set alone.** It answers "new or seen?" 7.6 to 7.9 million times a
  second on one core, and 103 million on 12. That is with 20 million distinct
  16-byte states, each tested five times in random order.
  - Prefetching the next 32 slots raises that to 11.9 and 137 million.
  - With prefetching, 64-byte states still reach 9.3 and 93 million.
- **MCLamportMutex, compiled by hand.** The state is packed into 11 words, and
  the actions are written as integer code.
  - It finds TLC's counts: 724,274 distinct, 2,729,079 generated, depth 61.
  - Medians of 5 runs, by worker count:

    | Workers | 1 | 2 | 4 | 8 | 12 |
    |---|---|---|---|---|---|
    | Seconds | 0.157 | 0.087 | 0.047 | 0.030 | 0.030 |

  - That is 82x TLC on one core and 126x on 12. It is 133x and 321x the
    interpreter.
  - TLC's times include about 0.5 s of JVM start-up.

So the search is not the bottleneck. Evaluation is, by two orders of magnitude.

## Goals

- **TLC's answers** on every model the engine runs, checked against the
  interpreter: the verdict, the distinct states, the depth, and the length of
  the shortest counterexample. TLC's order is not required: not its generated
  count, the order it explores successors in, or which of several equally short
  counterexamples it shows (decided by Leo, 2026-11-29, under Rationale).
- **Within 3x of hand-compiled code on one core.** On MCLamportMutex, that is
  under 0.5 s.
- **With all cores, 100x TLC** on the corpus's large models, those TLC takes
  10 s or more to check.
- **Every core helps.** On models with a million states or more, 12 workers are
  at least 6x faster than 1.
- **No external dependencies** unless Leo approves one. The backend question
  below asks about one.

## Non-goals

- Liveness, as in RFD0001.
- Replacing the interpreter. It stays the oracle, and it runs what the engine
  doesn't support yet.
- Storing states on disk. A model must fit in memory. At about 80 bytes a
  state, 48 GB holds about 600 million states.

## Guide-level explanation

`spock check` runs the compiled engine when it supports everything the model
uses, and the interpreter otherwise. When the interpreter runs, it says why. `--engine interp` forces the interpreter.
`--engine compiled` turns an unsupported construct into an error that names it.

A model goes through four steps:

1. **Compile.** Operators are inlined. Expressions at the constant level are
   evaluated once, by the interpreter, and become literals. TLC's walk of an
   action (RFD0001, Semantics) becomes control flow.
2. **Lay out.** Each variable gets a layout from its type. A function over
   `1..3` becomes three fields, and a subset of `1..3` becomes a 3-bit set.
3. **Generate code.** The program becomes register bytecode, then machine code.
4. **Search.** Every worker expands states from the same level, and they all
   share one seen set.

### Example

`ReceiveAck` in LamportMutex:

```tla
ReceiveAck(p,q) ==
  /\ network[q][p] # << >>
  /\ LET m == Head(network[q][p])
     IN  /\ m.type = "ack"
         /\ ack' = [ack EXCEPT ![p] = @ \union {q}]
         /\ network' = [network EXCEPT ![q][p] = Tail(@)]
         /\ UNCHANGED <<clock, req, crit>>
```

TypeOK gives `ack \in [Proc -> SUBSET Proc]` and
`network \in [Proc -> [Proc -> Seq(Message)]]`, with `Proc == 1..3`. So `ack` is
three 3-bit sets and `network` is nine channels. `Next`'s `\E p, q` becomes two
loops, and the action becomes, in effect:

```rust
let chan = s.network[q][p];            // one field
if !is_empty(chan) && is_ack(head(chan)) {
    let mut t = *s;                    // a copy of a few words
    t.ack[p] |= 1 << q;                // EXCEPT writes one field
    t.network[q][p] = tail(chan);
    emit(&t);                          // hash, then insert into the seen set
}
```

`crates/spock_engine/bench/lamport_native.rs` is the whole spec written this
way. It is what the compiler should produce.

### Diagram

```mermaid
flowchart LR
  IR[spock_eval IR and model] --> C[compile: inline, fold, walk]
  C --> L[types and layouts]
  L --> B[register bytecode]
  B --> VM[VM]
  B --> MC[machine code]
  VM --> S[parallel search over one seen set]
  MC --> S
  I[interpreter] -. differential tests .-> S
```

## Reference-level explanation

### Architecture and boundaries

The crate `spock_engine` depends only on `spock_eval` and `spock_check`.
`spock check` calls `spock_engine::check` with a loaded `spock_eval::Model`,
and falls back to the interpreter when the engine declines the model. A
`.spock` file lowers to the same IR as a TLA+ spec (RFD0003), so the engine
compiles both.

As built in slice 2:

- `seen`: the shared seen set.
- `word`, `store`, `order`: words, the table that interns compound values, and
  their order.
- `rt`: the operators on words, mirroring the interpreter's `value.rs` and
  `builtins.rs`.
- `convert`: words to the interpreter's values and back.
- `code`, `compile`: the bytecode, and the compiler from the IR to it,
  including TLC's walk.
- `vm`: runs bytecode. It is portable, and it will be the reference for the
  machine code.
- `search`: the parallel breadth-first search.

Still to come: `layout` (slice 3) and `native` (slice 4).

### Values are words

A value is a 64-bit word, a tag and a payload.

- **Immediate values.** Booleans, integers, strings and model values. Strings
  and model values are interned ids, as in the interpreter. Integers are 32-bit
  and overflow is an error, as in TLC: `IntValue.val` is an `int`
  (`IntValue.java:48`), and `Naturals.Plus` raises `TLC_MODULE_OVERFLOW`
  (`Naturals.java:54–61`). The interpreter uses 64-bit integers today, a
  divergence to fix in it.
- **Compound values are hash-consed.** Sets, functions, records and sequences
  live in a concurrent table that stores each distinct value once. Two values
  are equal exactly when their words are. Equality is one comparison, and a
  state's hash is the hash of its words.
- **Canonical form.** A compound value is stored as an array of words. A set's
  elements are sorted in the interpreter's order, a function stores its domain
  and values, and a record's fields are sorted by name. Set operations merge sorted arrays,
  as the interpreter's do. Membership is a search over words, and only the
  ordering comparison looks inside compound values.
- **The table.** It is built like the seen set: per-worker arenas and one
  lock-free index. Values live for the whole run, as TLC's do.
- **Lazy sets are not values in the table.** `Nat`, `SUBSET S`, `[S -> T]`,
  `Seq(S)` and filters over infinite sets become predicates when they appear in
  `x \in S`, as the interpreter decides membership in them lazily.

### States are laid out from types

A state is a fixed array of words. Each variable's type decides its fields:

- **Bit fields.** Booleans, integer ranges, and enumerations of strings or
  model values.
- **Flattened.** A function with a finite constant domain, a record with fixed
  fields, and a tuple get one layout per component. So `network[q][p]` is one
  field, and `EXCEPT` writes one field.
- **Bit sets.** `SUBSET S` of a finite constant `S` with at most 64 elements.
- **One generic word**, an interned value, for anything else.

Types come from the checked invariants, such as TypeOK's conjunction of
`x \in T`, and from abstract interpretation of `Init` and `Next`.

Only a checked invariant can give a layout, because a state outside the
invariant ends the run anyway. Successors are built with one full word per
field, and packing checks each field's range. A value that doesn't fit means
the invariant giving the layout fails, and the engine reports that violation.

### Actions compile to code

The compiler reads the IR (`spock_eval::ir`) and the model.

1. **Inline.** Every operator is inlined. A recursive operator or function
   becomes a call. By-name arguments become substitution, which is what the
   interpreter's thunks compute.
2. **Fold.** An expression at the constant level is evaluated once, by the
   interpreter, and becomes a literal. This covers `Proc == 1..N`, `Message`
   and every constant definition, so they cost nothing per state.
3. **Walk.** TLC's `getNextStates` becomes control flow:
   - `\/` and `\E` branch.
   - `x' = e` assigns `x'` or tests it, depending on whether `x'` is assigned
     on that path. The compiler knows this per path.
   - Once every variable is assigned, the rest of the action is one guard.
   - The code after a branch is compiled once for each set of assigned
     variables that reaches it.

   `Init` is walked the same way. Every rule in RFD0001's "Semantics that must
   match TLC" applies, such as walking into an unbuilt function.
4. **Check.** Invariants and constraints compile as expressions.
5. **Generate.** The result is typed register bytecode, with explicit loops and
   branches, over a state's fields and words.

### The search

The search is the ceiling program's. Slice 2 also keeps TLC's order, which
parity no longer requires (Rationale). Positions, the sort of each level and
cutting a level at its first problem in TLC's order can go when they cost
speed. Any order that keeps breadth-first depth is then correct. As built in
slice 2:

- **Levels.** The search goes breadth first, one level at a time. Workers claim
  chunks of the frontier and insert successors into the shared seen set
  (`crates/spock_engine/src/seen.rs`).
- **Positions.** Each new state records where one-worker TLC would find it: its
  parent's index in the frontier, and its index among the parent's successors.
  When two workers find the same new state in one level, the smaller position
  wins a compare-and-swap. The next frontier is sorted by position. Parents,
  traces, the order of the next level, and the state `VIEW` keeps are then
  TLC's.
- **Problems.** A level that meets an invariant violation, a deadlock or an
  error is cut at the first problem in that order. The counts are the counts at
  that point, as in the interpreter's merge (`spock_check::Explorer::merge`).
- **Initial states.** They are found on one thread. Splitting `Init`'s first
  branches (`\E`, `x \in S`, `\/`) across workers is still to do.
- **Growing.** The seen set and the value table double between levels. Within a
  level, a worker that finds one more than half full asks for growth; every
  worker parks, and the last one grows the tables.

Each state costs about `4 * words + 32` bytes: its words, its slot in the
table, its position, and its place in a frontier.

### Falling back

The engine runs a model only if it compiles everything the model uses.
Otherwise the interpreter runs it, and spock says what the engine didn't
support. Supporting a construct in the engine is then a local change, checked
by the differential tests.

### Invariants

- **Same answers.** The engine and the interpreter agree on each model: the
  verdict, the distinct states, the depth, and the length of the trace. The
  conformance suite runs both (`conformance --engine compiled`), and
  `spock_engine/tests/agrees.rs` and the semantics tests compare them.
- **Same successors.** For states sampled from each corpus model, the two
  engines find the same multiset of successors (differential tests).
- **One word per value.** Two values are equal exactly when their words are.
- **Each state once.** The seen set stores each state once. While positions
  exist, a state's position is the least position that found it.

### Compatibility and migration

None. The interpreter stays, and `--engine interp` selects it.

### Security, privacy, and observability

Machine code is written to memory mapped `MAP_JIT`, and is executable only
while it isn't writable (`pthread_jit_write_protect_np` on macOS). A run logs
the engine, the layout of each variable, the compile time, and states per
second for each level.

### Rollout and validation

1. **Slice 1, done.** The seen set, and the ceilings measured above.
2. **Slice 2, done.** Words and interning, the compiler with one generic word
   per variable, the VM, and the parallel search in TLC's order, with
   differential tests. Target: 5x faster than the interpreter on one core.
   Results, below.
3. **Slice 3.** Layouts from types. Target: within 5x of hand-compiled code on
   one core.
4. **Slice 4.** Machine code. Target: within 3x of hand-compiled code, and 100x
   TLC with all cores on the large models.

Each slice is measured against the named baseline, the interpreter and TLC at
`87ce795`, with 1 and 12 workers, and the raw data is committed. The benchmark
models are MCBakery, MCLamportMutex, MultiPaxos_MC_small, VoteProof,
GameOfLife, Paxos/MCPaxos, TLCSailfish1, cf1s_folklore, SlushMedium and
MCBoulanger.

A slice merges when the conformance suite passes with both engines.

#### Slice 2's results

- **Correctness.** On the 138 models TLC checks in 10 s or less, the engine
  runs 106 and gives TLC's exact answers, generated counts included, on 105.
  The other, SpanTreeRandom, uses `RandomElement`: TLC's counts change from
  run to run, and the engine agrees with the interpreter. Eleven models fall
  back to the interpreter: ten use `SYMMETRY` or `VIEW`, and VoteProof
  compiles to more than 4M instructions.
- **Speed.** One run each, one worker, wall seconds, on a machine others were
  using:

  | Model | Interpreter | Compiled | TLC at `87ce795` |
  |---|---|---|---|
  | MCLamportMutex | 21.8 | 9.8 | 12.9 |
  | MCBakery | 15.5 | 7.1 | 8.2 |
  | GameOfLife | 15.0 | 24.5 | 9.1 |
  | TLCSailfish1, to depth 13 | 15.2 | 31.7 | |

  The engine is 2.2x the interpreter where the model compiles, short of the 5x
  target. It is slower where a recursive operator is the hot path, because it
  calls the interpreter for it and converts values each way. Compiling
  recursive operators as calls removes that cost. A benchmark with repeated
  runs and committed data comes before slice 3.

## Drawbacks

- A second implementation of TLA+'s semantics to keep right. The interpreter
  and the differential tests are the price of that.
- Interned values are never freed during a run.
- Type inference can fail on a spec without a type invariant. Such a spec runs
  with generic words, or on the interpreter.
- Machine code is per architecture. AArch64 and x86-64 are two backends to
  keep right, and the VM is a third engine.

## Rationale and alternatives

### Proposed design

The ceiling program shows that words, layouts and compiled code are where the
100x is. Each slice keeps every model working, since the interpreter runs what
the engine doesn't support, and each slice is measured against the same
baseline.

### The backend (decided: our own emitter)

| Option | Code | Compile time | Dependencies | Work |
|---|---|---|---|---|
| Own emitter, AArch64 first | as good as we make it | microseconds | none | most |
| Cranelift | good, from a mature optimizer | milliseconds | Cranelift's codegen, frontend, jit, module and native crates, and theirs | least |
| Generate Rust, run rustc | LLVM's, as in the ceiling program | seconds per spec | a Rust toolchain wherever spock runs | little |
| The VM only | a dispatch for every instruction | none | none | none |

Decided, 2026-11-28: **our own emitter**, AArch64 first, then x86-64. Leo asked
for spock to compile `.spock` to native code at run time, on every core, and
for no new dependencies; this is the only option that does both. It needs no
dependency (`libc` is already one, for `mmap`). The VM is built anyway, as the
portable engine and the oracle for the emitter. The hot code is simple integer
code and calls into the value table, which a small emitter handles well.
Generating Rust gives the best code, but a toolchain on every machine and
seconds of compiling per edit don't fit a checker, even with RFD0002's cache.

### TLC's order (decided: not required)

Decided by Leo, 2026-11-29: spock must give results equivalent to TLC's, and it
may give up TLC's order to get there, as long as it is just as correct. Spock
must match TLC's verdict, distinct states, breadth-first depth and the length
of the shortest counterexample. It need not match TLC's generated count, its
order of successors and of new states, its value order, or which of several
equally short counterexamples it shows.

Keeping the order costs a position for each state (8 bytes) and a sort of each
level's new states. Slice 2 kept it, and gets TLC's generated counts too. It
can now go when it costs speed.

Two answers still depend on order when a run stops at a problem, and need a
rule of spock's own:

- **The distinct count at a violation.** TLC stops part way through a level.
  Without its order, only complete explorations give the same count.
- **Which problem is reported** when one level has several, such as a deadlock
  and an invariant violation. It must be deterministic, for example invariants
  before deadlock, or the least state in spock's value order.

### Other alternatives considered

- **Speed up the interpreter in place.** Interning values and allocating less
  would make it perhaps 2–3x faster. It would still walk trees, and hand-written
  code is 100x away.
- **Fingerprints instead of stored states**, as TLC does. That is 8 bytes a
  state, but two states can collide. RFD0001 chose exact states, and packed
  states are 16–48 bytes.
- **Caching transitions**, as LTSmin's PINS does. It remembers each action's
  result for the variables it reads. That helps when actions read little of the
  state, and it needs the dependency analysis this compiler does anyway. It
  could come later, on top.

### Do nothing

Spock stays slower than TLC, and RFD0001's 100x is not met.

## Prior art

- **SPIN** generates a C verifier for each model, and stores packed state
  vectors. The code specific to the model is what makes it fast.
- **LTSmin** runs a language-independent successor interface (PINS) over
  multi-core, lock-free hash tables. Laarman, van de Pol and Weber, "Boosting
  multi-core reachability performance with shared hash tables" (FMCAD 2010).
  The seen set follows that design.
- **Murphi** bit-packs states and reduces symmetry.
- **TLC** fingerprints states (`FP64`) and keeps its queues on disk.
- **Hash-consing.** Filliâtre and Conchon, "Type-safe modular hash-consing"
  (ML Workshop 2006).
- **Copy-and-patch.** Xu and Kjolstad, "Copy-and-patch compilation" (OOPSLA
  2021). It emits machine code from templates the compiler prepared, without a
  code generator at run time.

## Unresolved questions

### Before acceptance

- Integers. RFD0003 proposes 64-bit integers, with overflow an error, in place
  of TLC's 32-bit ones. It needs Leo's OK. A word's payload is 56 bits, so
  integers of 2^55 or more in magnitude would be stored in the value table.
- The rule for problems that depend on order (Rationale).

### During implementation

- Where layouts come from. For `.spock`, types are declared, so the `State`
  struct's field types give the layout directly. For TLA+, they still come from
  conjunctions of `x \in T` in a checked invariant.
- Compiling recursive operators as calls, with their own frames, in place of
  leaves.

Answered in slice 2:

- **The bytecode.** Registers, with explicit loops and builders. The code after
  a branch is a subroutine, compiled once for each combination of conjuncts
  left, assigned variables and what ends the walk.
- **Growing the seen set within a level.** The workers park, and the last one
  grows it.

### Out of scope

- Partial-order reduction, symmetry in compiled layouts, and liveness.

## Future possibilities

The cache (RFD0002) can keep compiled code and layouts between runs. Layouts
are a first step toward TLA++'s optional types. With actions compiled, caching
transitions and partial-order reduction become analyses of the compiled
program.
