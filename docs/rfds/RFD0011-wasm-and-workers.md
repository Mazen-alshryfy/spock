# RFD0011 - Spock in wasm, on Workers and Durable Objects

- Feature Name: `wasm`
- Status: Draft
- Author: Leo Ostera
- Start Date: 2026-12-03

## Summary

spock checks specs inside Cloudflare Workers and Durable Objects, compiled to
`wasm32-unknown-unknown`. A Worker calls `check(spec, model)` or `trace(spec, model,
events)` from JavaScript and gets the report `spock check --json` gives. A Durable Object
checks its own transitions as it makes them, a step at a time. There, no code may be made
at run time, so the engine runs the compiled bytecode with the VM's loop instead of machine
code. The loop is a second backend of the one engine (RFD0004). It computes each instruction
with the same functions machine code calls, and natively it gives the same answers on every
model in `specs/`. It takes 2.3 times as long as machine code, at the median of RFD0004's
benchmark models, and a third of the time Pulley, Cranelift's interpreter, takes. A check
in wasm has one worker and no clock, so its budgets count states. The engine's part is
implemented (08419fc), and so are the crate's `check` and `trace`, with a JavaScript wrapper
that replaces the module's instance after a call that doesn't return (214acd4, 3f3ee09,
66b78bb, c732249), and the engine's trace sessions (ea0c5fb). On every model in `specs/`
that the module can check, it gives the native build's report (8a9a8ca), and with the
option `text`, what the native build prints (7f7cd57). Its first tables
are small, so a check of a few states takes about 10 MiB of a Worker's 128 MB (54ea5af).
`TraceSession`'s bindings, the budgets and the tests in workerd are next.

## Motivation

Leo set the direction on 2026-12-03: spock should run in Workers and Durable Objects,
with `check` and `trace` entry points for JavaScript, an incremental trace checker a
Durable Object can use on its own transitions, a compact `.wasm`, budgets, and the
native engine's answers.

The use cases:

- **A Durable Object that checks itself.** An object with a spec, such as a lock, a
  counter or a queue, validates each transition against the spec before it commits it.
  A transition the spec doesn't allow is rejected, with the reason, and the object's
  state stays as it was. This is RFD0008's trace validation, live and one step at a time.
- **Checking as a service.** A Worker checks a spec someone sends it and answers with
  the report, with no spock install: a playground, CI without a toolchain, or an agent
  that writes specs.
- **Traces from production.** A Worker validates traces that services send it, in RFD0008's
  format, without a batch job.

Three facts constrain the design.

- **No code may be made at run time.** Workers don't allow `eval()`, `new Function`,
  `WebAssembly.compile`, or `WebAssembly.instantiate` of a buffer, "for security reasons"
  (Cloudflare's Web standards page). A probe under `wrangler dev` (4.148.0) built the
  smallest module from bytes. `new WebAssembly.Module`, `WebAssembly.compile` and
  `WebAssembly.instantiate` all failed with "Wasm code generation disallowed by embedder".
  The engine's machine code is Cranelift's, made at run time in executable memory
  (RFD0004, slice 5). It can't run there, and neither could wasm made at run time.
- **One thread, 128 MB.** An isolate has 128 MB of memory and no threads.
- **CPU time, not wall time.** A request may use 30 s of CPU by default, and up to 5
  minutes with `limits.cpu_ms = 300000` on the paid plan. A Durable Object's allowance is
  reset by each request or WebSocket message it gets. Workers stop the clock during CPU
  work, so `Date.now()` doesn't advance while a check runs, and a check can't time itself.

## Goals

- **The native engine's answers, exactly:** the same report as `spock check --json` and
  `spock trace --json`, timings aside, by the same engine.
- **No second implementation of the meaning.** RFD0004 made spock one engine so that no
  construct has to be right twice (One engine). The loop must not become a second engine.
- **Fast enough to fill the memory.** In 128 MB, a check holds a few hundred thousand
  states. Checking them should take seconds, well inside 30 s of CPU.
- **Stops on a budget.** A check stops after a number of states, and says so, rather than
  running out of CPU or memory.
- **A compact `.wasm`.** A Worker may be 64 MiB, uncompressed, since 2026-09-04. A smaller
  module still starts faster.
- **Tested in workerd,** not only in node.

## Non-goals

- Threads in wasm. Workers have none.
- Proofs and symbolic checking (RFD0009) in wasm, in this RFD's first phase. `spock_smt`'s
  own prover is pure Rust and could follow. z3 and cvc5 run as subprocesses and can't.
- The GPU (RFD0010), the cache (RFD0002), and the oracle (RFD0003) in wasm.
- Reading TLA+. spock reads only `.spock` files, in wasm too.

## Guide-level explanation

A Worker imports the module and checks a spec:

```ts
import { check, initSync } from "spock-wasm";
import wasm from "spock-wasm/spock_wasm_bg.wasm";
import source from "./counter.spock";

initSync({ module: wasm });

export default {
  async fetch(): Promise<Response> {
    const report = check(source, { model: "small", maxDistinct: 200_000 });
    return Response.json(report);
  },
};
```

`report` is what `spock check counter.spock --model small --json` prints: the outcome,
the counts, the depth and the counterexample. A check that passes the budget stops with an
error that says so, as `--max-distinct` does.

A Durable Object checks its own steps. It opens a trace session on its spec, then pushes
each transition, as a line of RFD0008's format, before it commits it:

```ts
import { TraceSession } from "spock-wasm";
import source from "./counter.spock";

export class Counter extends DurableObject {
  session = new TraceSession(source, "counter", { state: { x: 0 } });
  x = 0;

  incr(by: string): number {
    const step = { action: "incr", args: [by], state: { x: this.x + 1 } };
    const verdict = this.session.push(step);
    if (!verdict.ok) throw new Error(verdict.reason);
    this.x += 1;
    return this.x;
  }
}
```

A step the spec allows is accepted, and the session keeps the states that match the trace
so far. A step it doesn't allow is rejected with RFD0008's explanation, and the session is
left as it was before the step.

Natively nothing changes. Machine code runs everything, and `SPOCK_VM=1` runs the loop
instead, for comparing the two.

`check` and `trace` are the crate's wrapper's, `spock.js` (The crate). `TraceSession` is
this RFD's design, and its names may change while it is written.

## Reference-level explanation

### Two backends (implemented, 08419fc)

`spock_engine` has a `Backend`:

```rust
pub enum Backend {
    /// Machine code, which Cranelift makes at run time.
    MachineCode,
    /// The VM's loop, which runs the bytecode an instruction at a time.
    Vm,
}
```

`check_on(program, options, backend)` and `validate_on(program, trace, options, backend)`
choose it. `check`, `seed` and `validate` keep their signatures. They take
`Backend::default()`, which is machine code, or the loop in wasm or under `SPOCK_VM=1`.

The compiler is the same for both. It makes the same bytecode, `code::Inst`, and with
machine code it also gives that bytecode to Cranelift (`compile::machine_code`). In wasm,
the Cranelift crates aren't dependencies, and asking for machine code is an error.

The loop, `Vm::exec`, matches on each instruction and names every field of every
instruction, so an instruction added to the bytecode doesn't build until the loop runs it
too. An instruction's work is done once, by functions both backends call:

- **The operations** on values, `op1`, `op2`, `op3` and `build`, and the heap's.
- **The VM's methods** for the instructions with state: `call_fn`, `ret`, `fail`, `fresh`,
  `split`, `unsplit`, `emit`, `iter_range`, `stack_mark`, `stack_reset`, and the slot and
  field accessors. Machine code calls them through its helpers (`vm/native.rs`), and the
  loop calls them directly.
- **Inline.** What machine code does without a call, such as moves, jumps, tests and loop
  steps, the loop does in a line. Where machine code takes a fast path past a function,
  such as reading a slot or a small integer's index, the fast path must give the
  function's answer.

This is how the loop avoids being the second engine RFD0004 rejected. The meaning of a
construct lives in the compiler and the shared functions. The backends only decide how
the bytecode's control flow runs, and comparisons check that they agree:

- `tests/backends.rs`: both backends on every model in `specs/` but the 13 that a debug
  build takes over two seconds on, to 1,000 distinct states. It takes 4 s.
- `SPOCK_VM=1 cargo gc test -p spock_engine`: the engine's tests, with the answers they
  expect, on the loop.
- `redteam/engine/backend_diff.py specs`: `spock check --json` on both, every model, in
  full.

### One worker, on the caller's thread (implemented, 08419fc)

Wasm has no threads (`threads::THREADS` is false), so a search there has one worker.

A search with one worker runs it on the coordinator's thread, on every target. The
coordinator does the worker's part of each task itself, the initial states, a level, or a
liveness job, where it would otherwise wait at the workers' barriers (`Shared::run_task`).
The native tests at one worker therefore run the path wasm runs. Without threads, a check
runs on the caller's stack, not on a thread with a 256 MiB stack, and a table grows on
the caller's thread (`store::in_parallel`).

### No clock (implemented, 08419fc)

On `wasm32-unknown-unknown`, reading std's clock panics. `clock::Instant` is std's
`Instant` elsewhere, and there a moment whose durations are all zero. No answer depends on
time. The engine reports the time a check took as 0, and `spock_wasm` reports instead what
JavaScript's `performance.now()` measured around the engine's work (7f7cd57). Browsers and
node advance that clock while code runs. Workers don't, so that code can't time what it
shares a machine with, and there the time is still 0.

### Budgets (planned)

A check stops at `Options::max_distinct` distinct states, checked at the end of each
level, and RFD0008's `trace::Options::max_states` bounds a trace's frontier. Wasm adds
`max_generated`, a budget of successors computed, which bounds CPU time where the clock
can't: a level's work is in its successors, and a model with few distinct states can
compute many. Both budgets end the check with an error that names the budget, as
`--max-distinct` does. A budget is an option that changes the answer, so it is in the
report's cache key (RFD0002).

### Memory (measured: 8a9a8ca, 54ea5af)

A module's memory never shrinks, so its size after a check is what the check needed of a
Worker's 128 MB. `redteam/wasm/parity.py` measures it on every model (Validation).

In wasm, a table's memory is taken whole when it is made, where natively a page costs
nothing until it is used (`zeroed_slots`). So the tables start small in wasm (54ea5af). The
store and the seen set start at 2^14 slots rather than 2^20. A store's chunk is 2^16 words
rather than 2^20, with 2^13 chunks to an arena, which make the 4 GiB wasm32 has, and a seen
set's chunk is 2^12 states rather than 2^16. The tables grow as they fill, as natively. A
smaller chunk changes values' ids, and no answer: sets, maps and symmetry order values by
their contents (`order::cmp`), and the search keeps states in the order it finds them.

A check of 1,000 states or fewer now takes 9.1 to 17.2 MiB, 10.4 at the median, where it
took 25.9 to 61.2 MiB (60 models), and 8 MiB of it is the stack. The median model takes
11.8 MiB, and 129 of the 149 models the module checks fit in 128 MiB. Past 100,000 states,
a state takes 100 to 993 bytes, 271 at the median, and the largest check in `specs/` takes
577 MiB.

`max_distinct` bounds a search's states, not a liveness check's product graph, which grows
with the states and the property's automaton. bcast_folklore's `four` has 501,552 states,
and its check takes 7.6 GB natively. In wasm, a vector of its product passes wasm32's limit
of 2 GiB on one allocation, at 2,368 MiB, and the panic aborts the call, as
`RuntimeError: unreachable` (Unresolved: a memory budget).

### Calls that don't return (implemented, 66b78bb, c732249, 585fa12)

A call into the module can stop without returning: at a trap, a `WebAssembly.RuntimeError`
to JavaScript, which is what a panic is in wasm, or when V8 runs out of its own stack and
throws a `RangeError`. Either way V8 unwinds the module's frames without their epilogues,
and the module's memory stays as the call left it. The stack pointer isn't restored, and
the allocator, or whatever else the call was changing, may be half done. The audit found
the first (P1-Z): at 3f3ee09, in node 26, a few checks too deep for V8's stack left every
later check on the instance throwing "memory access out of bounds". The second could make
a later check answer wrong.

So no call runs on an instance after one that stopped:

- **`spock.js` replaces the instance.** After any exception from the bindings but a
  `SpockError`, the module's own error for options it can't read, thrown once the call has
  returned, it makes a new instance of the compiled module with wasm-bindgen's
  `__wbg_reset_state`, and then rethrows. That takes under 0.1 ms at the median in node
  (0.06 to 0.10 ms in four runs of 50), and the old instance's memory goes with it: after
  garbage collection, node's resident memory is 62.2 MiB after 100 new instances, each
  checking a spec, and 64.1 MiB after 2,500. Until V8 collects it, though, a replaced
  instance keeps its memory, so calls failing in a burst hold more for a while.
  wasm-bindgen's glue keeps one instance per JavaScript module, so whatever imports
  `spock.js` in an isolate shares it, and a replacement is for all of them.
- **The module refuses every call into an instance that wasn't replaced.** A flag is set as
  a call starts and cleared as it returns, so a call that stopped leaves it set, until the
  instance is replaced. Each call is refused with an error that says why, and asks
  wasm-bindgen for a new instance after it (`handler::schedule_reinit`). The glue allocates
  a call's arguments before the call and frees its answer after it, outside the flag, so
  the allocator has a flag of its own: an allocation that finds the last one unfinished
  refuses its call the same way (c732249). Code that calls the bindings itself gets a
  refused call, or several where V8's stack is too short to ask for a new instance, and
  never an answer from an instance a call stopped in.

The audit found the first version wrong (P2-AW, at 66b78bb). A refusal cleared the flag:
`then_some(Call)` makes the guard before it asks, and drops it on a refusal. Where V8's
stack ran out as the refused call asked for a new instance, nothing replaced the instance,
and the next call ran on it. Each call that stopped there left the stack pointer lower,
until it left the module's memory and every call trapped with "memory access out of
bounds". The audit's `redteam/wasm/little_stack.mjs --raw` trapped so in each of its six
runs in node 26, as in each of four of ours, on chains 50 to 500 deep. With the fix, in six
runs of 40 rounds at five depths, 70,059 to 80,903 calls a run ended in a `RangeError` and
67,557 to 77,799 in a refusal, with no trap and no changed report. `spock.js` replaces the
instance after any exception, so it met neither: in 40 rounds, 162,936 `RangeError`s and no
changed report. `js/bindings.test.mjs` checks the bindings so, in a process of its own:
after the thousands of calls of the other tests, the stack's layout no longer shows the
case.

A deep spec was the audit's way to stop a call so. At dec9423, in node 26, a fresh instance
checked chains of `||`, `&&` and `+` up to 2,075 levels deep, of `else if` up to 2,074,
nested parentheses up to 2,225, and `0 - (0 - ..)` up to 1,519, and threw a `RangeError` a
level deeper. The front end grows its stack natively (dec9423), which it can't in wasm, so
there it limits nesting to 512 levels, with an error the report gives (f5d9673), and each of
those shapes stops at it. A call still runs out of V8's stack where its caller has used
most of it: the crate's tests check a spec nested 100 deep from as deep in JavaScript as
they can go, and some of the calls overflow in the front end's frames. The module's stack
is 8 MiB (`.cargo/config.toml`), where Rust's default in wasm is 1 MiB, and not the 64 MiB
first planned: it is part of the module's memory, which a Worker's 128 MB includes. At each
of the depths above, V8's stack, about 1 MB, ran out first.

JavaScriptCore gives a Worker less stack than V8 and SpiderMonkey do (the audit's P2-AZ, in
WebKit through Playwright: Safari's engine). There calls nested 150 deep ran out of it, as
did `any` steps 150 deep, `if` steps 250, `elif` steps and parentheses 300, and tuple types
350, all in the front end: its parser's `postfix`, `list`, `expr`, `binary_inner`, `branch`
and `type_expr_inner`, and its lowerer's `step` and `step_block`. Which depth passes
depends on which of JavaScriptCore's tiers runs those functions, and once other checks had
warmed them up, a `||` of 511 terms ran out too. Chromium and Firefox hold the 512 levels.
`spock.js` throws such a call as a `RangeError` that says what happened, with the engine's
error as its cause, and replaces the instance, so the next check gets its report (585fa12).

Since 52db0cf the front end lowers chains of `||`, `&&`, arithmetic and `else if` without
recursing, and in wasm charges each level of the other shapes by the stack it takes, so the
same specs check in every browser and in Workers: calls, `any` steps, patterns and nested
types under 100 deep, parentheses and tuple types under 200, `if` steps and `!` under 150,
`elif` steps and a step's lets under 300, and flat chains about 500. Since 2e61f7c it
builds the error at the limit once its frames have unwound, and the error says that
nested calls, blocks and lists count as several levels. In each of WebKit, Chromium and
Firefox, all 464 checks of 232 nested specs, run forward and then reversed in one Worker,
gave a report or the error at the limit, and on every model in `specs/` the module still
gives the native build's report.

A `TraceSession` lives in its instance, so a replacement loses it. wasm-bindgen marks each
object with the instance it came from, so a lost session's finalizer doesn't free memory in
the new instance. A Durable Object would open a new session on the events it has.

### The crate (in part: 214acd4, 3f3ee09, 66b78bb, 7f7cd57)

`crates/spock_wasm` is a `cdylib` built with wasm-bindgen (decided by Leo, 2026-12-03). It
parses and type-checks a spec with `spock_syntax` and `spock_types`, which read no files,
and checks it with `spock_engine`. So it can't check a spec that uses another file
(RFD0005), as 34 of the 184 models in `specs/` do. Its reports are `spock check --json`'s
and `spock trace --json`'s, written by the same code, `spock_report::json`, which the JSON
moved to from `crates/spock/src/json.rs` (c6db20f). Its bindings, `check` and `trace`, take
and give JSON text. `js/spock.js` wraps them for JavaScript: options as an object, the
report parsed, and a new instance after a call that doesn't return. With the option `text`,
a report also has as its `text` what `spock check` or `spock trace` prints for it, without
color, by the same code (7f7cd57). JSON gives tuples, sets and sequences all as arrays, and
maps as arrays of pairs, so a page that shows a report needs the text to tell `{r1 ->
Working}` from `[(r1, Working)]`, and people expect errors with their source, and behaviors
with each step's changes, as `spock` prints them. The text's Spock quote was picked by a
64-bit hash taken as a `usize`, which is 32 bits in wasm, so the module picked another quote
than the native build (b13f2d2). A Worker loads the module with Wrangler's static import,
`import wasm from "./spock_wasm_bg.wasm"`. The `wasm-release` profile builds it: release,
with fat LTO, and `strip = false`, since stripping drops the `target_features` section
wasm-bindgen reads. At 7f7cd57 the module is 1.84 MB, and 604 KB gzipped. The text added 232
KB, and 78 KB gzipped: 138 KB of it is annotate-snippets, which renders `spock`'s errors.

`TraceSession` is RFD0008's validation, a step at a time. The engine's side is
`trace::Session` (ea0c5fb). `open` compiles the model. `push` takes the next event and
answers how many states the run could be in after it, or gives the report of why no
behavior matches it, and leaves the session as it was before. `behavior` gives a behavior
that matches the events so far. `trace::validate` is a client of it. A session's calls run
on a big stack natively, as `validate`'s do, and where they are called in wasm. The bindings
are planned. A session keeps each event's line and the states the run could be in after
it, so its memory grows with the trace (Unresolved).

### Validation (in part: 8a9a8ca, 2bf2499)

- **Parity in wasm (implemented, 8a9a8ca).** `redteam/wasm/parity.py` runs every model in
  `specs/` with native `spock check --json`, and with the module under node through
  `spock.js`, and compares the reports, timings aside. It compares `spock trace --json` with
  the module's `trace` too, on `redteam/engine/trace_diff.py`'s traces: each counterexample
  as it is, its states alone, its actions alone and reversed, and lines that observe
  nothing. Since 2bf2499 it compares the module's text with what `spock check` and `spock
  trace` print, too. At 7f7cd57, 149 models and 559 traces give the same reports and the
  same text, and none differ. 34 models use another file, and bcast_folklore's `four`
  throws (Memory).
- **workerd (planned).** Tests in `workers/` run on `@cloudflare/vitest-pool-workers`: a
  Worker checks specs and compares the reports with native JSON, and a Durable Object
  validates its own transitions and rejects one the spec doesn't allow.

## Drawbacks

- **Two backends to keep equal.** The functions they share carry most of the meaning, but
  the control flow is written twice, and machine code's fast paths can drift from the
  functions they skip. Only the comparisons above would notice.
- **The loop is slower.** It takes 1.95 to 3.03 times as long as machine code on RFD0004's
  models (Rationale). Natively that costs nothing, since machine code runs there. In wasm,
  only one core works, and a check of 10 million states would neither fit in 128 MB nor
  finish in 30 s of CPU.
- **Single-threaded in Workers.** A Worker can't spread a check over cores. Splitting one
  check across Durable Objects would take a distributed seen set.
- **One worker runs on the coordinator's thread natively too.** This changes how a native
  check with one worker runs, though not what it answers: `workers_diff.py` finds no
  difference at 1, 3 and 8 workers on 184 models.

## Rationale and alternatives

### The VM's loop (decided by Leo, 2026-12-03)

The loop RFD0004 retired on 2026-11-30 (42e983e) came back, rebuilt on the shared functions.
On RFD0004's benchmark models, at 08419fc, with 1 worker and medians of 3 runs, the two
engines taking turns on a shared machine (`bench/results/2026-12-03-08419fc-loop-jit.json`;
Pulley's column is `bench/results/2026-12-03-b079897-pulley-jit.json`'s):

| Model | Distinct states | Machine code (s) | Loop (s) | Loop / machine code | Pulley / machine code |
|---|---|---|---|---|---|
| paxos | 25 | 0.030 | 0.013 | 0.43 | 1.22 |
| cf1s_folklore | 2,057,174 | 3.717 | 7.238 | 1.95 | 3.94 |
| multi_paxos | 343,796 | 0.627 | 1.224 | 1.95 | 5.36 |
| paxos_commit | 1,321,761 | 4.048 | 8.048 | 1.99 | 5.65 |
| sailfish | 109,604 | 3.080 | 6.490 | 2.11 | 8.22 |
| vote_proof | 6,962 | 0.125 | 0.285 | 2.28 | 9.03 |
| bakery | 655,200 | 0.893 | 2.082 | 2.33 | 4.61 |
| lamport_mutex | 724,274 | 0.952 | 2.271 | 2.39 | 7.46 |
| game_of_life | 65,536 | 0.762 | 1.843 | 2.42 | 7.19 |
| slush | 9,886,336 | 13.127 | 38.678 | 2.95 | 8.32 |
| boulanger | 7,866,982 | 10.811 | 32.749 | 3.03 | 11.13 |

The ranges and medians are over the ten models past 25 states. Paxos's 25 take
milliseconds, most of them in making machine code.

- **Against machine code:** the loop takes 1.95 to 3.03 times as long, 2.30 at the median.
  On paxos it is faster, 0.013 s to 0.030 s, because it makes no machine code, which suits
  a Durable Object's small checks.
- **Against Pulley:** Pulley takes 2.6 to 4.9 times as long as the loop, 3.4 at the median.
- **Against the old loop:** the loop is as fast as it was before it was retired. It takes
  0.75 to 1.04 times the old loop's time, 0.92 at the median, against
  `bench/results/2026-11-29-3fe70cb-jit-vm.json`. Its ratio to machine code grew from 1.43
  at the median, because machine code got 1.3 to 2.4 times faster since, 1.7 at the median.

How fast the loop runs in V8 isn't measured yet. Pulley's loop ran about as fast in node as
natively, 13.9 ns an iteration against 13.3, which suggests the loop will too.

### Pulley (tried, `exp/pulley`)

Pulley is Cranelift's bytecode, run by an interpreter (`pulley-interpreter`), and the
Cranelift crates build for wasm32. The engine's lowering to Cranelift would then run in
wasm unchanged, with no second backend to keep equal. A spike ran it in node as wasm32. On
Pulley, the `pulley` feature (5c56e4d, on `exp/pulley`) passed all 202 engine tests, and
`backend_diff.py` found no difference from machine code on 184 models.

It was too slow. It takes 3.9 to 11.1 times as long as machine code on the ten models,
7.3 at the median (`bench/results/2026-12-03-b079897-pulley-jit.json`). In a profile of
sailfish, 89% of the samples are in Pulley's dispatch loop: the lowering inlines many small
operations, and each becomes an interpreted Pulley instruction. Pulley's tail-call
dispatch changed its times by 0.92 to 1.11 (`2026-12-03-b079897-pulley-tail-vs-match.json`).
Leo chose the loop for the speed, which means more can be checked in a Durable Object.

### Wasm made at run time (impossible)

Lowering a model to a wasm module and instantiating it, as a JIT to wasm, would run at
nearly native speed. workerd forbids making wasm at run time.

### Wasm made ahead of time (rejected)

A wasm module made from each spec before deployment, and deployed with the Worker, would
also run at nearly native speed. It needs a code generator to wasm beside the one to
Cranelift: a second lowering to keep equal, larger than the loop, and a build step for
every spec a Worker checks. A Worker couldn't check a spec it is sent.

### Machine code only (doing nothing)

spock wouldn't run in Workers. A Worker could call a native spock elsewhere instead, a
container or a server. That costs a network round trip and a deployment, and a Durable
Object couldn't validate its steps synchronously, inside its own transaction.

## Prior art

- **everystate** (0.4.3) builds its checker for `wasm32-unknown-unknown`. It walks a tree
  and runs closures it compiles from the spec, on one thread. It exports a plain C ABI
  (`es_alloc`, `es_add_module`, `es_check`, `es_conform`), imports `env.es_print` and
  `env.es_now`, makes a fresh instance per call, links with a 64 MiB stack, and weighs
  2.6 MB. spock takes the fresh instance from it, after a call that doesn't return rather
  than for each call.
- **spock_gpu's CPU evaluator** (`crates/spock_gpu/src/eval.rs`, RFD0010) is a second
  evaluator in the tree, kept equal to the engine by comparing answers, as the loop is.
- **RFD0004's VM.** The loop ran everything until 2026-11-30, and machine code was checked
  against it. Now the comparison goes both ways.

## Unresolved questions

### Before acceptance (for Leo)

- **The interface.** Leo chose wasm-bindgen. A plain C ABI, as everystate's, has no
  generated JavaScript and no version of the wasm-bindgen CLI to match.

### During implementation

- **The loop's speed in V8.** Under node, at a load of about 11, the module took 2.97 times
  as long as native machine code at the median, and 1.41 to 4.73 times, on the 31 models
  native takes 0.5 s or more for (54ea5af). A measurement on a quiet machine is to come.
- **The `.wasm`'s size** with `opt-level = "z"`, against release's 1.84 MB.
- **A memory budget (for Leo).** `max_distinct` doesn't bound a liveness check's product
  (Memory), and a state takes 100 to 993 bytes. A budget in bytes, counted by the module's
  allocator and checked where `max_distinct` is and as the product grows, would end a check
  with an error that names it before the check outgrows a Worker.
- **A session's memory (for Leo).** A session keeps each event's line and states, so a
  Durable Object's session grows with its trace. Natively, `spock trace` on a counter's
  trace, which keeps the same and the trace too, peaks at 19.6 MiB at 10,000 events, 87.5
  MiB at 100,000, and 756 MiB at 1,000,000. A session that gives out its frontier, the
  states the run could be in, and opens from one, would keep a Durable Object's memory flat
  and outlive an eviction. A refusal would then explain only the steps since it opened.
- **The session's frontier.** A trace with hidden steps may keep many states between lines.
  `max_states` bounds it, and the right default for a Durable Object is to be measured.

### Out of scope

- Splitting a check across Durable Objects.
- `spock_smt` in wasm: its prover without rayon or subprocesses, in a phase of its own.

## Future possibilities

- **A browser playground.** The same module runs in a browser.
- **wasm threads**, where a host has them, through `SharedArrayBuffer`: the search's workers
  as wasm threads. Workers don't have them.
- **The loop natively** for very small checks, where making machine code takes longer than
  checking: paxos takes 0.013 s on the loop and 0.030 s on machine code.
- **Fused instructions.** Common sequences of instructions, run as one, would cut the
  loop's dispatch, as long as machine code makes the same of them.
