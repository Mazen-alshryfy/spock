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
$ spock check lost_update.spock --model two_procs
```

A spec is ordinary data and functions: the state is a struct, an action returns the next state,
and an invariant is a function to `Bool`. Spock checks the same properties TLA+ does (invariants,
deadlock, temporal properties under fairness, refinement) and gives the same answers as TLC. An
external oracle checks that on ports of the TLA+ examples.

Status: being rebuilt around the language. See [RFD0001](docs/rfds/RFD0001-spock-language.md) for the language,
[RFD0004](docs/rfds/RFD0004-compiled-engine.md) for the engine, [RFD0003](docs/rfds/RFD0003-the-oracle.md) for the oracle and
[RFD0002](docs/rfds/RFD0002-never-rerun-unchanged-checks.md) for the cache.
