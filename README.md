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

Status: spock checks assumptions, invariants, step properties, deadlock, temporal properties
under weak and strong fairness, refinement (steps, initial states and fairness), and symmetry.
Next are views. [`specs/`](specs/) has 125 ports of tlaplus/Examples; the oracle checks 180 of
their models against TLC, or everystate where TLC takes too long, and spock agrees on every
one. See [RFD0001](docs/rfds/RFD0001-spock-language.md) for the language,
[RFD0004](docs/rfds/RFD0004-compiled-engine.md) for the engine,
[RFD0003](docs/rfds/RFD0003-the-oracle.md) for the oracle,
[RFD0002](docs/rfds/RFD0002-never-rerun-unchanged-checks.md) for the cache, and the drafts
[RFD0005](docs/rfds/RFD0005-refinement.md) for refinement and specs in several files,
[RFD0006](docs/rfds/RFD0006-liveness.md) for liveness and
[RFD0007](docs/rfds/RFD0007-symmetry-and-views.md) for symmetry and views.

## License

MIT, in [`LICENSE`](LICENSE). The specs in [`specs/`](specs/) are ports of
[tlaplus/Examples](https://github.com/tlaplus/Examples), MIT-licensed by the TLA+ project and
its contributors. [`crates/everystate`](crates/everystate/) is Matt Carey's everystate, MIT,
with its own [`LICENSE`](crates/everystate/LICENSE). [`crates/spock_cache`](crates/spock_cache/)
is vendored from [oxc](https://github.com/oxc-project/oxc)'s `oxc_cache`, MIT, with oxc's
[`LICENSE`](crates/spock_cache/LICENSE).
