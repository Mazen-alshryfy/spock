# RFD0002 - Never re-run an unchanged check

- Feature Name: `result-and-state-space-cache`
- Status: Draft
- Author: Leo Ostera
- Start Date: 2026-11-26
- Updated: 2026-11-29

## Summary

Spock keys every result by everything it depends on: the spock build, the spec
(every file it reads), the code linked to it, and the run parameters that can
change the answer. It keeps results and explored state
spaces in a content-addressed cache built from the mechanisms of `oxc_cache`
(from the `oxfmt --cache` work): BLAKE3 digests, a checksummed and atomically
written cache directory, a store bounded by generations, and the build's binary
digest. If none of the inputs changed, spock prints the earlier answer without
exploring. If only the invariants changed, it checks the stored states instead
of exploring again.

## Motivation

Model checking is the slowest step in working with a spec, and most runs
repeat work that has already been done:

- CI checks every model on every commit, even when the commit only touched
  code or docs.
- After editing an invariant, a model checker explores the whole state space
  again, although the states reachable under `init` and `next` are the same.
- Every worktree of a repository checks the same specs from scratch.

TLC's `-recover` resumes a run from a checkpoint, but it doesn't check that
the inputs are the same as before, so it can't be trusted to skip work.

## Goals

- An unchanged check answers instantly, with the same output and exit code.
- A check whose state graph is unchanged (an edit to an invariant, a comment,
  or an unrelated definition) re-checks the stored states without exploring.
- A run stopped at a violation resumes from where it stopped once the
  violation is fixed, if the state graph didn't change.
- The cache never changes an answer.

## Non-goals

- Reusing part of a state graph after `init` or `next` change. That's
  incremental model checking, which is a research problem of its own.
- A shared remote cache. The keys are content addresses, so one can be added
  later without changing them.

## Guide-level explanation

The cache is on by default. `--no-cache` skips it for one run, and
`--cache-location` (or `SPOCK_CACHE_DIR`) moves it. Its default location is
the user's cache directory (`~/Library/Caches/spock` on macOS,
`$XDG_CACHE_HOME/spock` or `~/.cache/spock` elsewhere), so all worktrees of a
repository share it.

```console
$ spock check specs/paxos_commit.spock      # explores, then saves the result and the states
two_rms: ok, 1,321,761 distinct states, depth 28 (15,242,979 generated in 2.86 s)

$ spock check specs/paxos_commit.spock      # nothing changed
two_rms: ok, 1,321,761 distinct states, depth 28 (15,242,979 generated in 2.86 s)
spock: answered from the cache (checked 2026-11-26 10:31:07)

$ $EDITOR specs/paxos_commit.spock          # edit only State::consistent
$ spock check specs/paxos_commit.spock
two_rms: ok, 1,321,761 distinct states, depth 28 (15,242,979 generated in 0.40 s)
spock: re-checked the invariants on 1,321,761 cached states
```

(The times above illustrate the flow. They are not measurements.)

Stdout and the exit code are those of a run without the cache. The one line
about the cache goes to stderr.

`--link PATH` names code the run's result depends on: a file, or a directory
whose files are all linked. Model checking alone doesn't read code, so its
results depend only on the spec. Links are for runs that do read code: a
pipeline that generates the spec's constants from the implementation now, and
trace validation and model-based tests later (RFD0001, future possibilities).
A run with links is answered from the cache only if every linked file is
unchanged.

## Reference-level explanation

### What a result depends on

| Input | Decides the result | Decides the state space |
|---|---|---|
| The spock build: version and binary digest (`BuildId`) | yes | yes |
| What the run read: the spec's files, every path it looked for one at and didn't find, and the linked code | yes, by content | no |
| The state graph: the state type, constants' values, `init`, `next`, constraints, symmetry and view, and the definitions they use | (covered by what was read) | yes, semantically |
| Parameters that change the answer: the model, `--max-distinct` | yes | the model |
| Workers, output format, cache location | no | no |

A run records what it reads with oxc_cache's `Recorder`: each file as it reads
it, and each path where it looked for a file and found nothing. That second
kind matters once a spec can `use` other files (RFD0001): a file added where
the run looked for one would change what it reads, so the earlier answer no
longer holds. The recording is the run's `Inputs`.

The **result key** is the digest of the build, `Inputs::fingerprint` (what
was read, not when) and the parameters. A run is identified by its **shape**:
the build, the current directory, the path arguments, the model chosen, `--link` and
the parameters. Each shape keeps its last run's `Inputs` and result key in
`runs/`. The next run of that shape first calls `Inputs::recheck`, which takes
a `stat` of each input, reads only the files whose `stat` changed, and returns
`None` if anything reads differently. If everything holds, the result key is
the same, and the answer comes from the store without parsing the spec.

The **state-space key** covers only what decides which states are
reachable. It is the digest of the model's `spock_ir` reachable from `init`,
`next`, the constraints, symmetry and view, with spans left out, and of the
constants' values. An edit that leaves that IR the same, such as a
comment, formatting, an invariant, or a definition `next` doesn't use, keeps
the state space.

A key is `Digest::of` (BLAKE3 over JSON, which is self-delimiting) of a
versioned struct. `FORMAT` (`v1`) names the on-disk layout, and a different
version's directory is never read. Recorded paths are as the run named them,
so a run from the same place in another worktree records the same paths. The
state-space key has no paths, so worktrees share state spaces wherever they
run from.

### What is not cached

A result that can't be keyed by everything it depends on isn't kept. Spock has
nothing whose result depends on something outside the inputs, such as the
time, randomness or the environment, and nothing that prints during a run,
whose output a cached answer wouldn't repeat. If it gets any, a run that uses
them is uncacheable, and says so on stderr.

### Storage

```text
<cache>/v1/
  builds                 binary digests by path and stat (oxc_cache BuildId)
  runs/<shape>           each run shape's last Inputs and result key
  store                  results by result key (oxc_cache Store)
  spaces/<key>.space     explored state spaces, by state-space key
```

- **Results** live in the `Store`, which is bounded by generations (128 runs)
  and size (64 MiB). A result is the verdict, the counts, the depth, the
  counterexample (states and action labels), and when and how long the
  original run took.
- **State spaces** are one file each. A space file holds a header (format,
  key, the state's fields, status), the states in breadth-first order,
  each state's parent, and two bits per state: *expanded* and *has
  successors*. The payload is checksummed with BLAKE3 and written through a
  temporary file and a rename. `spaces/` keeps the 32 most recently used
  spaces, and a hit touches its file.
- **Inputs** are rechecked by `stat`, so an unchanged file isn't read. As in
  oxc_cache, a `stat` is trusted only outside the 2-second racy window, and
  a file is hashed from the same bytes the run parsed (`Recorder::read`,
  which spock adds to the vendored crate).

### Answering a run

1. Recheck the last `Inputs` of this run's shape. If they hold and the
   store has their result, print it and exit with its code (**result
   hit**). The spec isn't parsed.
2. Otherwise, load the spec and the model with a `Recorder`. If the spec
   uses anything uncacheable, run uncached.
3. **State-space hit:** load the states and check the invariants on them, one
   level at a time. A violation found at level *k* is a shortest
   counterexample: levels before *k* are complete and had none. Then check
   for deadlock: an expanded state with no successors. If the space was
   partial (the earlier run stopped at a violation) and no violation was
   found, resume the search from the states not yet expanded.
4. **Miss:** explore.
5. Save the result, and the state space if it grew.

### Failure semantics

The rules are those of oxc_cache. Anything missing, corrupt, of another
format, or unreadable is a miss. Anything unwritable is skipped. A crash while
writing leaves the previous file, because writes go through a rename. Two runs
writing at once each merge into the store as it is on disk when they save.

### Invariants

- A run answered from the cache prints the same stdout and exits with the
  same code as the same run without the cache. The only difference allowed is
  which of several shortest counterexamples is shown, which also varies
  between uncached runs with more than one worker.
- A cached answer is only used under a key covering the build, the content
  of every file the run read, every path it found missing, and the
  parameters.
- A stored state space is only used under a key covering the build and the
  semantic digest of the state graph.

### Validation

- The vendored `spock_cache` keeps oxc_cache's property tests (digests,
  corruption, retention, stat races).
- End-to-end tests: run, edit (comment, invariant, `next`, constant, linked
  file), run again. Each run's stdout and exit code must equal a `--no-cache`
  run's, and stderr must name the path the cache took (result hit, re-check,
  or exploration).
- Corrupting or truncating any cache file makes the next run explore.

## Drawbacks

- State spaces take disk space: about as many bytes as the states take in
  memory. Retention bounds it, but a user checking a billion-state model needs
  to know where the bytes go (`spock cache` reports it, later).
- The semantic digest is spock's own definition of "the same state graph".
  A bug in it would reuse the wrong states. The result key doesn't depend on
  it, and the tests above compare the reuse path with fresh runs.

## Rationale and alternatives

- **Hash whole files for the state space too:** simpler, but then a comment
  edit would re-explore, and editing an invariant is exactly the loop people
  run most often.
- **Per-definition incremental exploration:** reuse part of the graph after
  `next` changes. Out of scope (see non-goals).
- **A project-local cache (`.spock/`):** easier to see, but worktrees would
  not share it. `--cache-location` covers CI caching of a known directory.

## Prior art

- **oxc_cache** (`oxc-project/oxc`, from the `oxfmt --cache` PR and the
  `oxlint --cache` branch that added `Recorder` and `Inputs`): the
  mechanisms spock vendors as `spock_cache`, and its rules: key results by everything
  they depend on, never let the cache change an answer, trust a `stat` only
  outside the racy window.
- **Git's racy index:** the reason a `stat` taken in the same tick as a write
  can't be trusted.
- **Bazel and Turborepo action caches:** content-addressed results keyed by
  every input of an action.
- **TLC's checkpoints (`-recover`):** resuming a search, without checking that
  the inputs are the same.

## Unresolved questions

### Before acceptance

- Should the cache be on by default? This RFD says yes, because a hit can't
  change an answer. `oxfmt` makes it opt-in.
- Is `--link` the right name and grain, or should a `spock.toml` declare each
  model's linked code once?

### During implementation

- The space file's encoding: the engine's fixed-size words, which could be
  mapped into memory directly.

### Out of scope

- A remote cache. Garbage collection beyond count and size limits.
