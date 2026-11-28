# speck

Check your TLA+ specs in a fraction of the time, and never check the same thing twice.

speck is a model checker for TLA+. It reads the same `.tla` and `.cfg` files as TLC and gives the
same answers: the same distinct states, the same verdict, the same shortest counterexample. It aims
to give them 100x faster, and an unchanged check answers instantly from its cache.

```console
$ speck check specifications/transaction_commit/TwoPhase.tla
```

Status: prototype. See [RFD0001](docs/rfds/RFD0001-speck-prototype.md) for the design and
[RFD0002](docs/rfds/RFD0002-never-rerun-unchanged-checks.md) for the cache.
