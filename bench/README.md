# Benchmarks

`run.ts` answers one question: how long do `spock check` and TLC take to check the same model,
on one worker and on every core, and do they agree? The models are the ports in
`specs/pairs.json`; TLC checks the TLA+ spec each was ported from, with its config. TLC is the
baseline, run as `spock_oracle` runs it (RFD0003), with `-workers` set per point.

A point is one engine, one model and one number of workers: one unmeasured warm-up run, then
`--repeats` measured runs. A run is the whole command, timed with the wall clock around it. For
spock that is parsing, type checking, compiling and checking; for TLC it includes the JVM's
start. Each run records the answer (verdict, distinct states, depth), its exit code and the
load averages when it started.

```console
$ cargo gc build --release -p spock-cli
$ node bench/run.ts --examples ~/Developer/github.com/tlaplus/Examples/main \
    --tlc ~/.cache/spock/tlc-deps/tools/tla2tools.jar \
    --class-path ~/Developer/github.com/tlaplus/tlapm/main/library \
    --class-path ~/Developer/github.com/tlaplus/CommunityModules/main/modules \
    --models lamport_mutex,bakery,game_of_life,paxos_commit --workers 1,4,8,12 --repeats 3
$ node bench/plot.ts bench/results/RUN.json
```

- `--models` names ports by file (`specs/NAME.spock`); `--engines spock,tlc` picks engines.
- `--workers` lists the worker counts; `--repeats` the measured runs per point.
- `--deadline` stops a run after that many seconds (900 by default); it is recorded as a
  timeout.
- `--name` names the run; by default it is the date and the commit.
- `--baseline BIN --baseline-commit SHA` adds spock built from an earlier commit as a third
  engine, `baseline`. Spock and the baseline take turns, run by run, so a change in the
  machine's load touches both. Build the baseline in its own worktree, never by stashing.
- `--tlc-repeats` and `--tlc-warmup no` give TLC fewer runs: a long TLC run varies little,
  and the large models take minutes each.

Results go to `bench/results/RUN.json` after every point, with the commit, whether the tree
was dirty, the machine, the TLC and Java versions and the full configuration. `plot.ts` draws
`RUN.svg` from them, the median of each point against workers on linear axes from zero, and
prints a table of the medians with parity: spock's verdict, distinct states and depth against
TLC's with one worker, whose depth is exact, and against the baseline's, which a change to the
engine must not alter. Points from other result files can be added, so a run of spock alone
can be drawn against an earlier run of TLC.

Caveats:

- The machine may be shared. Compare the load averages in the results before trusting a run,
  and rerun points taken under load.
- TLC's time includes the JVM's start, about half a second. That is what a user waits for, but
  it dominates small models.
- TLC with several workers reports a depth that is an estimate, and its generated count varies.
