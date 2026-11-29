# spock

A model-checking language: TLA's logic of actions in a small Rust, checked by a compiled,
multicore engine.

```rust
type Pc = | Ready | Done

struct State { x: Int, procs: Map<Proc, Pc> }

impl State {
    action step(self, p: Proc) -> State {
        require self.procs[p] == Ready;
        self with { x = self.x + 1, procs[p] = Done }
    }
}
```

```console
$ spock check specs/lost_update.spock --model two_procs
error: invariant State::no_lost_update is violated
  --> specs/lost_update.spock:39:8
   |
39 |     fn no_lost_update(self) -> Bool {
   |        ^^^^^^^^^^^^^^
a shortest behavior to a state that violates it, 5 states:
  1  State::init
       x = 0
       pc = {a -> Read, b -> Read}
       reg = {a -> 0, b -> 0}
  2  State::read(a)
       pc[a] = Write
  3  State::read(b)
       pc[b] = Write
  4  State::write(a)
       x = 1
       pc[a] = Done
  5  State::write(b)
       pc[b] = Done
two_procs: 12 distinct states, depth 5 (13 generated in 0.04 s)
```

A spec is ordinary data and functions: the state is a struct, an action returns the next state,
and an invariant is a function to `Bool`. Spock checks the same properties TLA+ does (invariants,
deadlock, temporal properties under fairness, refinement) and gives the same answers as TLC. An
external oracle checks that on ports of the TLA+ examples.

Status: spock checks invariants, step properties, deadlock, the safety parts of temporal
properties, and a refinement's steps and initial states. Next is liveness under fairness,
which also checks a refinement's fairness, then symmetry and views. [`specs/`](specs/) has 119
ports of tlaplus/Examples; the oracle checks 169 of their models against TLC, or everystate
where TLC takes too long, and spock agrees on every one, short of the liveness it doesn't
check yet. See [RFD0001](docs/rfds/RFD0001-spock-language.md) for the language,
[RFD0004](docs/rfds/RFD0004-compiled-engine.md) for the engine, [RFD0003](docs/rfds/RFD0003-the-oracle.md) for the oracle,
[RFD0002](docs/rfds/RFD0002-never-rerun-unchanged-checks.md) for the cache, and the drafts [RFD0005](docs/rfds/RFD0005-refinement.md) for
refinement and specs in several files and [RFD0006](docs/rfds/RFD0006-liveness.md) for liveness.
