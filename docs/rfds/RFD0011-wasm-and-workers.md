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
66b78bb). `TraceSession`, the budgets and the tests in workerd are next.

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
    const verdict = this.session.push({ action: "incr", args: [by], state: { x: this.x + 1 } });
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

- `tests/backends.rs`: both backends on every model in `specs/` but the 13 that a debug build
  takes over two seconds on, to 1,000 distinct states. It takes 4 s.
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
time. The time a check took is reported as 0.

### Budgets (planned)

A check stops at `Options::max_distinct` distinct states, checked at the end of each
level, and RFD0008's `trace::Options::max_states` bounds a trace's frontier. Wasm adds
`max_generated`, a budget of successors computed, which bounds CPU time where the clock
can't: a level's work is in its successors, and a model with few distinct states can
compute many. Both budgets end the check with an error that names the budget, as
`--max-distinct` does. A budget is an option that changes the answer, so it is in the
report's cache key (RFD0002).

### Memory (estimates, to be measured)

Natively, peak memory over distinct states is 161 to 765 bytes on five benchmark models
(paxos_commit 161, lamport_mutex 183, multi_paxos 354, bakery 411, sailfish 765), and a
small check, vote_proof's 6,962 states, takes 36 MiB. A state's words are 64-bit in wasm too, so 128 MB should
hold between about 100,000 and 700,000 states. The seen set and the store start with
2^20 slots each. In wasm, smaller tables would leave more room for states.

### Calls that don't return (implemented, 66b78bb)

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
- **The module refuses a call into an instance that wasn't replaced.** A flag is set as a
  call starts and cleared as it returns, so a call that stopped leaves it set. The next
  call is refused with an error that says why, and asks wasm-bindgen for a new instance
  after it (`handler::schedule_reinit`). Code that calls the bindings itself gets one
  refused call, never an answer from memory that can't be trusted. Where the stack pointer
  has left the stack, a call traps before the module can refuse it, and only the host can
  replace the instance.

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

A `TraceSession` lives in its instance, so a replacement loses it. wasm-bindgen marks each
object with the instance it came from, so a lost session's finalizer doesn't free memory in
the new instance. A Durable Object would open a new session on the events it has.

### The crate (in part: 214acd4, 3f3ee09, 66b78bb)

`crates/spock_wasm` is a `cdylib` built with wasm-bindgen (decided by Leo, 2026-12-03). It
parses and type-checks a spec with `spock_syntax` and `spock_types`, which read no files,
and checks it with `spock_engine`. Its reports are `spock check --json`'s and
`spock trace --json`'s, written by the same code, `spock_report::json`, which the JSON moved
to from `crates/spock/src/json.rs` (c6db20f). Its bindings, `check` and `trace`, take and
give JSON text. `js/spock.js` wraps them for JavaScript: options as an object, the report
parsed, and a new instance after a call that doesn't return. A Worker loads the module with
Wrangler's static import, `import wasm from "./spock_wasm_bg.wasm"`. The `wasm-release`
profile builds it: release, with fat LTO, and `strip = false`, since stripping drops the
`target_features` section wasm-bindgen reads. At 66b78bb the module is 1.55 MB, and 505 KB
gzipped.

`TraceSession` (planned) is RFD0008's validation, a step at a time. `trace::validate`
matches a whole trace, line by line. A session keeps the frontier after the lines pushed so
far, and `push` takes the next line's step from it.

### Validation (planned)

- **Parity in wasm.** A script runs every model in `specs/` with native `spock check --json`,
  and with the `.wasm` under node, and compares the reports.
- **workerd.** Tests in `workers/` run on `@cloudflare/vitest-pool-workers`: a Worker checks
  specs and compares the reports with native JSON, and a Durable Object validates its own
  transitions and rejects one the spec doesn't allow.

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

- **The loop's speed in V8.**
- **The `.wasm`'s size** with `opt-level = "z"`, against release's 1.55 MB.
- **Memory in wasm:** states per megabyte, the initial tables' sizes, and whether 128 MB
  holds the estimate above.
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
