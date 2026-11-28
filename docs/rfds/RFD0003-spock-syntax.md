# RFD0003 - The .spock syntax

- Feature Name: `spock-syntax`
- Status: Draft
- Author: Leo Ostera
- Start Date: 2026-11-28
- Updated: 2026-11-28

## Summary

Spock has a syntax of its own, the `.spock` file. A `.spock` file is a module
and the models that check it. It means what TLA+ means, because it parses to
the same syntax tree as TLA+ (`spock_syntax::ast`). `spock import` reads a TLA+
spec and its TLC config and prints that tree as `.spock`, keeping the spec's
definitions and names. `spock check X.spock` checks it. The syntax has no
layout rule, no backslash operators and no `.cfg`: `all` and `any` blocks
replace `/\` and `\/` lists and quantifiers, and models are declared in the
file. Types are sets, so `var x: T` is a type invariant.

## Motivation

Leo decided on 2026-11-28 that spock reads its own syntax and imports TLA+
(RFD0001, Rationale). TLA+'s syntax is the main cost of writing TLA+ specs:

- Aligned `/\` and `\/` lists are column-sensitive. A conjunct one space to the
  left ends the list, and the error SANY reports is somewhere else.
- Operators are written `\in`, `\cup`, `\A`, `\E`, `\X`, `\o`, or in Unicode.
- A model is split between the `.tla` and a `.cfg` with its own grammar.
- `TypeOK` is a convention, an invariant that a `.cfg` may or may not check.

Spock checks a TLA+ spec only after importing it, so the import has to keep
the spec's meaning exactly, and the conformance suite has to keep proving it.

## Goals

- **Every corpus spec imports.** All 678 `.tla` and `.cfg` files in
  `tlaplus/Examples` print as `.spock` and parse back to the same tree, spans
  aside.
- **Same answers.** Every corpus model spock passes from TLA+ passes from its
  import, with the same verdict, distinct and generated counts, and depth.
- **One tree.** Both syntaxes parse to `spock_syntax::ast`; there is one
  lowering to keep right.
- **No layout rule, no backslash operators, no `.cfg`.**
- **Readable imports.** An import keeps the spec's definitions, names and
  structure, and reads like a spec written in `.spock`.

## Non-goals

- Type inference or type checking beyond declared types being invariants.
- Keeping TLA+ comments and formatting: the tree has neither (see
  Unresolved questions).
- Exporting `.spock` back to TLA+.
- Proofs: an import keeps a theorem's statement, not its proof, as the TLA+
  parser does today.
- PlusCal.

## Guide-level explanation

TwoPhase from the corpus, imported:

```console
$ spock import specifications/transaction_commit/TwoPhase.tla
Wrote TwoPhase.spock, from TwoPhase.tla and TwoPhase.cfg.
$ spock check TwoPhase.spock
```

Written by hand, it reads (abridged):

```spock
module TwoPhase

const RM

type RMState = "working" | "prepared" | "committed" | "aborted"
type Message = { type: "Prepared", rm: RM } | { type: "Commit" | "Abort" }

var rmState: RM -> RMState          // types are sets, so this line is TypeOK
var tmState: "init" | "committed" | "aborted"
var tmPrepared: Set[RM]
var msgs: Set[Message]

init {
  rmState = { rm -> "working" for rm in RM }
  tmState = "init"
  tmPrepared = {}
  msgs = {}
}

action RMPrepare(rm: RM) {          // each line is a conjunct: a guard or x' = e
  rmState[rm] == "working"
  rmState' = rmState with [rm] = "prepared"
  msgs' = msgs | {{ type: "Prepared", rm }}
}                                   // variables not assigned are unchanged

action TMRcvPrepared(rm: RM) {
  tmState == "init"
  {type: "Prepared", rm} in msgs
  tmPrepared' = tmPrepared | {rm}
}

next = any {
  TMCommit, TMAbort,
  any rm in RM: any { TMRcvPrepared(rm), RMPrepare(rm), RMChooseToAbort(rm) },
}

invariant Consistent =
  all r1, r2 in RM: not (rmState[r1] == "aborted" and rmState[r2] == "committed")

model ThreeRMs {                    // replaces the .cfg
  RM = {:r1, :r2, :r3}
  check Consistent
}
```

- A block `{ ... }` is a conjunction: one conjunct per line, or separated by
  commas. `any { ... }` is a disjunction. Neither depends on columns.
- `all x in S: P` is `\A x \in S : P`, and `any x in S: P` is `\E`. `any x in
  S { ... }` is `\E` over a block, as `all x in S { ... }` is `\A`.
- A variable an action doesn't assign keeps its value (RFD0001, Semantics).
- `var x: T` declares `x` and checks `x \in T` on every state, before the
  model's invariants. A literal in a type is its singleton set, so `"init" |
  "aborted"` is `{"init", "aborted"}`.
- A model names its constants' values and what to check. `{:r1, :r2}` is a
  set of model values. `init` and `next` default to `Init` and `Next`.

`spock check X.spock --model NAME` checks one model; with a single model the
flag can be left out. The exit codes and output are RFD0001's.

## Reference-level explanation

### One tree, two syntaxes

The `.spock` parser produces `spock_syntax::ast::Module`, the TLA+ parser's
tree. The tree gains what `.spock` can say and TLA+ can't, which the TLA+
parser leaves empty:

- `OpDecl.ty: Option<Expr>`: a declared type, on a constant or a parameter.
- `Unit::Variables(Vec<VarDecl>)`, where `VarDecl { name, ty: Option<Expr> }`.
- `Unit::Model(ModelDecl { name, config: Config, span })`: a model, holding
  the `cfg::Config` a `.cfg` parses to.

A `.spock` file holds one or more modules. The first is the spec, and the
others are modules it extends or instantiates; the loader finds a module in
the file first, then as `Name.spock` next to it, then among the standard
modules.

Everything else in the tree means what it means for TLA+, and the lowering in
`spock_eval` doesn't know which syntax a tree came from, except that declared
variable types become invariants (below).

The keyword a definition starts with (`def`, `action`, `init`, `next`,
`invariant`, `property`, `type`) is not in the tree. It documents the
definition, and the printer chooses it: `init` and `next` for the definitions
`Init` and `Next`, `invariant` and `property` for what a model checks,
`init` and `next` also for the definitions a model names as its `init` and
`next` (`init TPInit { ... }`), `type` for a body that reads as a type,
`action` for a body that primes a variable, and `def` otherwise.

### Lexical structure

- Comments: `// to the end of the line` and `/* nested /* blocks */ */`.
- Names: letters, digits and `_`, with at least one letter, so TLA+'s `2PC`
  and `1aMessage` stay names. A name that is a keyword, or a TLA+ operator
  symbol, is written in backticks: `` `next` ``, `` `\prec` ``, `` `+` ``.
- Numbers: decimal digits.
- Strings: `"..."` with TLA+'s escapes (`\"`, `\\`, `\n`, `\t`, `\r`, `\f`).
- Model values, only in models: `:name`, the colon touching the name.
- Keywords: `module extends const var type def action init next invariant
  property assume theorem instance local recursive model all any choose if
  then else case other let in not and or with for lambda true false unchanged
  enabled always eventually domain union subseteq supseteq times Set`. The
  words inside a model block (`check`, `spec`, `constraint`, ...) are
  keywords only there.
- Newlines matter only inside blocks, below.

### Blocks and newlines

A block is the body of a module, a model, a definition written `{ ... }`,
`all { }`, `any { }`, `case { }` and `let { }`. Its items are separated by
commas or newlines, and a trailing comma is allowed. A newline ends an item
unless the next line starts with a binary operator (`and`, `+`, `|`, `in`,
`not in`, ...), which continues it, so long expressions break before or
after an operator. An operator in backticks and a `.` at the start of a line
start a new item: `` `+`(a, b) = e `` in a `let`, `.f = e` in a `with`. Inside `( )`, `[ ]` and set braces newlines are
whitespace. No rule depends on a column.

### Grammar

```text
file        = module+
module      = "module" name ["extends" names] item*        (to the next "module" or the end)
item        = "extends" names
            | ["local"] "const" decl ("," decl)*
            | "var" var ("," var)*
            | "recursive" decl ("," decl)*
            | ["local"] kw head ("=" expr | block)
            | ["local"] "instance" name ["(" subst,* ")"]
            | ["local"] "instance" name ["(" decl,* ")"] "=" name ["(" subst,* ")"]
            | "assume" [name "="] expr
            | "theorem" [name ["=" expr]]
            | "module" name ["extends" names] "{" item* "}"     (a nested module)
            | "model" name "{" model-item* "}"
kw          = "def" | "action" | "invariant" | "property" | "type" | "init" | "next"
head        = name ["(" decl,* ")"] | name "[" bounds "]" | `op` "(" decl,* ")"
            | (nothing, after "init" or "next": the name is Init or Next)
decl        = name [":" type] | name "(" "_",* ")" | `op`
var         = name [":" type]
subst       = name "=" expr
block       = "{" expr (sep expr)* [sep] "}"                   (a conjunction)
bounds      = bound ("," bound)*
bound       = pattern ["in" expr]        (names before the last "x in S" share its set)
pattern     = name | "[" name,* "]"
```

### Expressions

From loosest to tightest. A chain (`and`, `or`, `times`) is one node, as in
the TLA+ parser, so `a and (b and c)` keeps its parentheses.

| Level | Operators | Grouping | TLA+ |
|---|---|---|---|
| 2 | `=>` | right | `=>` |
| 4 | `<=>` `~>` `-+->` | none | same |
| 6 | `or` | chain | `\/` |
| 8 | `and` | chain | `/\` |
| 10 | `not e` (prefix) | | `~` |
| 10 | `==` `=` `!=` `<` `>` `<=` `>=` `in` `not in` `subseteq` `supseteq` | none | `=` `#` `\in` `\notin` ... |
| 11 | `S -> T` | right | `[S -> T]` |
| 12 | `@@` | left | `@@` |
| 14 | `:>` | none | `:>` |
| 16 | `\|` `&` | left | `\cup` `\cap` |
| 16 | `\` | none | `\` |
| 18 | `..` | none | `..` |
| 20 | `+` `-` `++`, `times` | left, chain | `+` `-` `\o` `\X` |
| 26 | `*` `/` `%` | left | `*` `\div` `%` |
| 28 | `^` | none | `^` |
| 30 | `e'` `f[a]` `r.f` `e with ...` | postfix | |

Arithmetic groups as in most languages: `a + b - c` is `(a + b) - c`. TLA+
puts `-` above `+` and `%` with `+`, so an import writes its `a + (b - c)` with
the parentheses; the tree is the same.

Any other TLA+ operator is written in backticks with TLA+'s precedence, at
twice its TLA+ level: `` a `\prec` b ``, `` s `\sqsubseteq` t ``, postfix
`` r `^+` ``. These come only from imports of specs that define them.

Prefix operators: `-e` (level 26), `domain f` (20), `union S` (18),
`unchanged e`, `enabled A`, `always P`, `eventually P` (10).

`=` and `==` are both TLA+'s `=`. The printer writes `=` for a conjunct that
assigns (`x' = e`, or `x = e` for a variable in `Init`) and `==` elsewhere.

Forms that extend as far right as they can, as in TLA+: `all`/`any`
quantifiers with `:`, `choose`, `if`, `let`, `lambda`, labels, and the value of
`with`. The printer puts them in parentheses unless nothing follows them.
Forms that close themselves: blocks, `case { }`, sets, records, tuples, and
quantifiers over a block.

### Every TLA+ construct

| TLA+ | `.spock` |
|---|---|
| `---- MODULE M ----` ... `====` | `module M` (to the next top-level `module`) |
| `EXTENDS A, B` | `extends A, B` |
| `CONSTANTS N, F(_, _), _ ++ _` | ``const N, F(_, _), `++` `` |
| `VARIABLES x, y` | `var x, y` |
| `Op(a, F(_)) == e` | `def Op(a, F(_)) = e` |
| `Op == /\ a /\ b` | `def Op { a, b }` (one conjunct per line) |
| `f[x \in S] == e` | `def f[x in S] = e` |
| `a \prec b == e`, `-. a == e`, `L^+ == e` | ``def `\prec`(a, b) = e``, ``def `-.`(a) = e``, ``def `^+`(L) = e`` |
| `LOCAL Op == e` | `local def Op = e` |
| `RECURSIVE F(_)` | `recursive F(_)` |
| `INSTANCE M WITH a <- e` | `instance M(a = e)` |
| `I(p) == INSTANCE M WITH a <- e` | `instance I(p) = M(a = e)` |
| `LOCAL INSTANCE M` | `local instance M` |
| `M!Op(x)`, `I(p)!Op`, `Init!1`, `A!:`, `A!<`, `A!@`, `A!(1, 2)` | the same |
| `ASSUME P`, `ASSUME A == P` | `assume P`, `assume A = P` |
| `THEOREM T == P` (proof dropped) | `theorem T = P` |
| `---- MODULE Inner ----` inside a module | `module Inner { ... }` |
| `TRUE`, `FALSE`, `BOOLEAN`, `STRING` | `true`, `false`, `BOOLEAN`, `STRING` |
| `/\ a /\ b`, `a /\ b` | `all { a, b }`, `a and b` |
| `\/ a \/ b`, `a \/ b` | `any { a, b }`, `a or b` |
| `~a`, `a # b`, `a /= b` | `not a`, `a != b` |
| `x \in S`, `x \notin S`, `S \subseteq T` | `x in S`, `x not in S`, `S subseteq T` |
| `S \cup T`, `S \cap T`, `S \ T` | `S \| T`, `S & T`, `S \ T` |
| `SUBSET S`, `UNION S`, `DOMAIN f` | `Set[S]`, `union S`, `domain f` |
| `a \div b`, `s \o t`, `A \X B \X C` | `a / b`, `s ++ t`, `A times B times C` |
| `IF c THEN a ELSE b` | `if c then a else b` |
| `CASE p -> a [] q -> b [] OTHER -> c` | `case { p => a, q => b, other => c }` |
| `LET a == 1  F(x) == x IN e` | `let { a = 1, F(x) = x } in e` |
| `\A x \in S, y \in T : P` | `all x in S, y in T: P` |
| `\E x, y \in S : P`, `\E x : P` | `any x, y in S: P`, `any x: P` |
| `\E <<a, b>> \in S : P` | `any [a, b] in S: P` |
| `\E x \in S : /\ a /\ b` | `any x in S { a, b }` |
| `CHOOSE x \in S : P` | `choose x in S: P` |
| `{a, b}`, `{}` | `{a, b}`, `{}` |
| `{x \in S : P}` | `{x in S if P}` |
| `{e : x \in S}` | `{e for x in S}` |
| `[x \in S \|-> e]`, `[x \in S, y \in T \|-> e]` | `{x -> e for x in S}`, `{x, y -> e for x in S, y in T}` |
| `[S -> T]` | `S -> T` |
| `f[a]`, `f[a, b]` | the same |
| `[a \|-> 1, b \|-> x]` | `{a: 1, b: x}` |
| `[a : S, b : T]` | `[a: S, b: T]`, and `{a: S, b: T}` in a type |
| `r.a` | `r.a` |
| `[f EXCEPT ![a] = e]` | `f with [a] = e` |
| `[f EXCEPT ![a][b].c = @ + 1, !.d = 2]` | `f with { [a][b].c = @ + 1, .d = 2 }` |
| `<<a, b>>`, `<<>>` | `[a, b]`, `[]` |
| `x'`, `UNCHANGED <<x, y>>`, `ENABLED A` | `x'`, `unchanged [x, y]`, `enabled A` |
| `[]P`, `<>P`, `P ~> Q` | `always P`, `eventually P`, `P ~> Q` |
| `[A]_v`, `<<A>>_v`, `WF_v(A)`, `SF_v(A)` | the same |
| `\AA x : F`, `\EE x : F` | `all var x: F`, `any var x: F` |
| `LAMBDA x, y : e` | `lambda x, y: e` |
| `lab :: e`, `lab(p) :: e` | the same |
| `F(+, 0)` (an operator as an argument) | ``F(`+`, 0)`` |

### Models

A model replaces a `.cfg`. Its body is a block of these items; the TLC section
each comes from is on the right.

| `.cfg` | `.spock` model item |
|---|---|
| `CONSTANT N = 3`, `S = {a, b}`, `M = M` | `N = 3`, `S = {:a, :b}`, `M = :M` |
| `N <- MCN` | `N = MCN` (a name is a definition, `:name` is a model value) |
| `F(1, "a") = TRUE` | `F(1, "a") = true` |
| `I!J!N = 2` | `I!J!N = 2` |
| `N = [Mod] 3`, `N <- [Mod] Def` | `N = 3 in Mod`, `N = Def in Mod` |
| `INIT I`, `NEXT N` | `init I`, `next N` (left out when they are `Init` and `Next`) |
| `SPECIFICATION Spec` | `spec Spec` |
| none of `INIT`, `NEXT`, `SPECIFICATION` | `no behavior` |
| `INIT I` without `NEXT` | `no behavior`, `init I` |
| `INVARIANT A B` | `check A, B` |
| `PROPERTY P` | `property P` |
| `CONSTRAINT C`, `ACTION_CONSTRAINT A` | `constraint C`, `action_constraint A` |
| `SYMMETRY S`, `VIEW V`, `ALIAS A` | `symmetry S`, `view V`, `alias A` |
| `CHECK_DEADLOCK TRUE`, `FALSE` | `check deadlock`, `allow deadlock` |
| `POSTCONDITION P` | `postcondition P` |
| `_PERIODIC A` (TLC's experimental sections) | `experimental _PERIODIC A` |

A model without `spec` and without `no behavior` takes `Init` for an `init`
it doesn't name, and `Next` for a `next`. `no behavior` turns that off, for a
`.cfg` with no behavior or with only one of `INIT` and `NEXT`. A model's values are a `.cfg`'s:
numbers, strings, booleans, model values and sets of them.

### Types

A type is an expression that denotes a set, read with two changes. A literal
(`"a"`, `3`, `true`) is its singleton set, and `{ f: T, ... }` is a set of
records, `[f: T, ...]` in TLA+. The rest is the expression syntax: `A | B`,
`S -> T`, `Set[T]` (`SUBSET T`), names, calls, sets and intervals. The two
changes apply at the positions a type can be: the whole type, the operands of
`|`, `&`, `\`, `->` and `times`, `Set[...]`, and the fields of a record set.
A call's arguments, a set's elements and the like are expressions.

Types appear after `:` in `var` and `const` declarations and in parameters,
and as the body of `type` definitions.

- **A variable's type is an invariant.** `var x: T` checks `x \in T` on every
  state the model checks invariants on, before the model's invariants, with
  the name `x: T`. Declared types are the model's first invariants, so a
  violation reports a type before any other invariant on that state.
- A constant's or a parameter's type is not checked yet (Unresolved
  questions).
- A `type` definition is a definition: `type T = "a" | "b"` is
  `T == {"a"} \cup {"b"}`.

### Declared types and TypeOK

Declared types must not change a model's verdict. TLC checks only the
invariants a `.cfg` names, and some corpus models don't name their `TypeOK`,
or name it in one `.cfg` and not another. So `spock import` keeps `TypeOK` as
a definition, and turns it into declared types only when all of these hold:

1. Every model the import writes checks it, as its first invariant.
2. It is a definition of the spec's own module with no parameters.
3. Its body is a conjunction (a list or `/\`s, nested or not) of conjuncts
   `x \in T` or `x \subseteq T` (which becomes `x: Set[T]`), each about a
   different variable of the spec's module.
4. No `T` mentions a variable, directly or through the module's definitions,
   and every `T` can be printed as a type.

The import then gives each of those variables its type and removes the
invariant from the models. It removes the definition too when nothing else
uses it. Variables `TypeOK` doesn't mention stay untyped. The conformance
suite checks the result: the verdict and the counts don't change.

The name `TypeOK` isn't special: the rule applies to the first invariant of
every model, whatever its name, when it has this shape.

### `spock import`

`spock import Spec.tla [--config Spec.cfg] [--output Spec.spock]` reads the
spec, and `Spec.cfg` unless `--config` names another. It writes, in order:

1. The spec's module, with one model per config, named after the config's
   file (`MCPaxos.cfg` is `model MCPaxos`).
2. Every module the spec extends or instantiates, directly or not, found where
   TLC finds it: next to the spec, then in the spec's own file. The standard
   modules spock builds in (`Naturals`, `Integers`, `Sequences`,
   `FiniteSets`, `TLC`, `Bags` and the proof modules) stay names in `extends`.

Then it applies the TypeOK rule above.

### `spock check`

`spock check X.spock [--model NAME] [--workers N]` loads the file's first
module as the spec, with the model's `Config`, and checks it as RFD0001
describes. A file with several models needs `--model`. `spock check Spec.tla
[--config Spec.cfg]` keeps working during development.

### The printer

`spock_syntax::print` prints a tree as `.spock`. It puts parentheses where the
grammar needs them, by the precedence table, so the parser rebuilds the tree it
was given. It chooses between forms that parse to the same tree for
readability: a block or `a and b`, `=` or `==`, and the definition keyword.
Spans are not printed, and a printed file's spans are its own.

### Invariants

- **Round trip.** For every corpus `.tla` and `.cfg` file, parsing it,
  printing the tree as `.spock` and parsing that gives the same tree, spans
  aside (`spock_syntax` test `round_trip`, over the corpus when it is present).
- **Import keeps the answers.** Every corpus model spock passes from TLA+
  passes when imported and checked as `.spock` (`conformance --via-spock`).
- **Declared types don't change a verdict**: the TypeOK rule above, checked by
  the same suite.
- **No new dependencies.** The lexer, parser and printer are hand-written.

### Rollout and validation

1. The tree additions, lexer, parser and printer, and the round-trip test.
2. `spock import` and `spock check X.spock`, and `conformance --via-spock`.
3. The TypeOK rule.
4. Answers to the questions below, which may change spellings; the round-trip
   and conformance tests guard each change.

## Drawbacks

- Two syntaxes for one tree. Everything in TLA+ needs a `.spock` spelling,
  rare constructs included (`Init!1`, labels, `\AA`, operators by symbol), and
  some of those spellings are TLA+'s.
- Imports lose comments, so an imported spec is harder to read than its
  source.
- Some names become keywords, and specs that use them get backticks
  (`` `next` ``).

## Rationale and alternatives

- **Option (b), our own syntax** (Leo, 2026-11-28). Quint's syntax (a) has its
  own semantics in places (lists, `nondet`), and TLA+ without the layout rule
  (c) keeps TLA+'s other corner cases. See RFD0001.
- **One tree, not TLA+ lowered to IR and IR printed** (Leo, 2026-11-28): an
  import keeps definitions and names.
- **Tuples are `[a, b]`**: it frees `<< >>` for `<<A>>_v`, and brackets are
  what most languages use for sequences.
- **`let { } in e`**, not `let a = 1 in e`: `in` is also membership, so `let a
  = x in S in e` would be ambiguous.
- **`case { p => e }`**, not `->`: `->` is the function set, and `=>` is what
  Rust's `match` uses.
- **Definition keywords outside the tree**: storing them would make a TLA+
  tree and its import differ. They can join the tree when spock checks them.
- **Do nothing**: keep checking `.tla`. It works today, and it keeps the
  layout rule and `.cfg` files for anyone writing new specs.

## Prior art

- **Quint**: a TLA+-based language with a programming-language syntax. Its
  `all { }`/`any { }` blocks are the model for spock's.
- **TLA+ PlusCal**: an algorithm language compiled to TLA+; spock's import goes
  the other way and keeps the meaning instead of translating it.
- **Alloy**: types are sets, and a field's declaration constrains it.
- **Haskell**: backticks make a name infix, as `` a `div` b ``.

## Unresolved questions

### Before acceptance (for Leo)

1. **Set difference.** `S - T` (the sketch) can't be told from integer minus
   without types, and the tree keeps TLA+'s `\` and `-` apart. Proposed for
   now: `S \ T`. The alternative is `-` for both, with the evaluator choosing
   by value and the import mapping `\` to it, so the round trip holds up to
   that one rewrite.
2. **Standard modules.** Should every `.spock` module see `Naturals`,
   `Integers`, `Sequences`, `FiniteSets` and `TLC` without `extends`?
   Proposed: no for now, as imports need `extends` to keep TLA+'s scoping.
3. **Temporal notation.** Proposed: keep `[A]_v`, `<<A>>_v`, `WF_v(A)` and
   `SF_v(A)`, which only imports use, and spell `[]` and `<>` as `always` and
   `eventually`.
4. **Tuples.** `[a, b]` (proposed), `<<a, b>>` or `(a, b)`?
5. **Equality.** `=` and `==` both mean equality, and the printer uses `=` for
   assignments. Or should `=` be allowed only as a block's conjunct?
6. **Types of constants and parameters.** Check them (a constant's type as an
   assumption, a parameter's as a guard), or keep them documentation
   (proposed for now)? Checking `const RM: Set[Atom]` also needs `Atom`, the
   set of model values.
7. **Definition keywords.** Should spock check them (an `invariant` is a state
   predicate, an `action` mentions primes), which puts them in the tree?
8. **The TypeOK rule** above: is converting only when every model checks it
   first the rule you want?

### During implementation

- The heuristics the printer uses to choose between `all { }` and `and`, and
  when to break lines.
- Whether a model's unnamed `init`/`next` should default only when the module
  defines `Init` and `Next`.

### Out of scope

- Comments in the tree, so imports keep them.
- A formatter that keeps a hand-written file's choices (keywords, blocks).

## Future possibilities

Declared types give the compiled engine (RFD0004) its state layouts directly,
without inferring them from `TypeOK`. Types on parameters and constants can
become checks, and later a static type checker. A formatter can follow once the
tree keeps comments.
