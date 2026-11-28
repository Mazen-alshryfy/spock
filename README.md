# spock

Check your specs in a fraction of the time, and never check the same thing twice.

spock is a model checker with TLA+'s semantics and a syntax of its own. `spock import` translates a
TLA+ spec and its TLC config into `.spock` files that mean the same thing, and `spock check` gives
TLC's answers for them: the same distinct states, the same verdict, the same shortest
counterexample. It aims to give them 100x faster, and an unchanged check answers instantly from its
cache.

```console
$ spock import specifications/transaction_commit/TwoPhase.tla
$ spock check TwoPhase.spock
```

Status: prototype. See [RFD0001](docs/rfds/RFD0001-spock-prototype.md) for the design,
[RFD0004](docs/rfds/RFD0004-compiled-engine.md) for the compiled engine, and
[RFD0002](docs/rfds/RFD0002-never-rerun-unchanged-checks.md) for the cache.
