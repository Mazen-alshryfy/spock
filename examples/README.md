# Spock by example

These small, standalone specs each ask one question about a system. Try the working model, then run its intentional failure to see what changes the answer. Start with `museum_capacity.spock` if you're new to actions and invariants.

```sh
spock test --workers 1 examples/
spock check examples/museum_capacity.spock --model ticketed_entry
spock check examples/museum_capacity.spock --model open_door
```

`spock test` passes when each model matches its `expect`, including intentional failures. `spock check` reports the actual verdict and shows the counterexample or diagnostic; it doesn't use `expect` to turn a failure into a success. For the whole catalogue at v0.13.0, use the Spock 0.13.0 CLI. If you’re reading a newer checkout, use a binary built from that checkout. The hosted playground has its own build and example list.

| Example | Question | Working model | Intentional failure |
| --- | --- | --- | --- |
| [Museum capacity](museum_capacity.spock) | Can the third visitor enter a gallery with two places? Learn guards, sets, invariants, and when unnamed participants can be treated symmetrically. | `ticketed_entry` | `open_door` admits a third visitor. |
| [Seat reservations](seat_reservations.spock) | Can booking an already-reserved seat displace its owner? Inspect map updates and a property comparing two states. | `first_booking_wins` | `booking_overwritten` changes an existing booking without growing the map. |
| [Tide ferry](tide_ferry.spock) | Must a ferry depart if the tide opens the channel again and again? Compare strong and weak fairness. | `recurring_windows` | `windows_missed` permits an infinite run that never sails. |
| [Recovery routes](recovery_routes.spock) | Does every reachable state still have a route to service? Compare a possible exit with inevitable recovery on the same graph. | `every_site_recoverable`, `can_wait_forever` | `recovery_not_inevitable` permits switching plans forever. |
| [Lease deadline](lease_deadline.spock) | After a request, how many **state changes** does releasing a lease take? Count the drain and release, not repeated unchanged states. | `two_changes` | `one_change` is one change short. |
| [Signed release](signed_release.spock) | Was this release reviewed on its **own history**? A review on another path to the same queued state doesn't count. | `reviewed_release` | `unsigned_release` reaches publication via the fast track. |
| [Retry delivery](retry_delivery.spock) | Does a positive chance on each retry guarantee delivery with probability one? Separate random outcomes from the scheduler's choices. | `fair_coin` | `scheduler_can_refuse` permits a scheduler that never retries. |
| [Sequence window](sequence_window.spock) | Does a byte sequence roll from `255` to `0` without changing its 64-bit stream ID? Contrast wrapping with saturation. | `wrap_safe` | `clamped_sequence` sticks at `255` on the second send. |
| [Stock ledger](stock_ledger.spock) | Does reserving or cancelling conserve stock? Strengthen a safety claim with a nonnegativity invariant for induction. | `conserved` | `lost_unit` forgets to return one unit on cancellation. |
| [Sensor trace](sensor_trace.spock) | Can a partial log of publications omit internal buffer fills? Match a trace containing only the visible actions. | `hidden_samples` | `stale_at_start` starts with an unexpectedly full buffer. |

## Try an inductive proof

```sh
spock prove examples/stock_ledger.spock --model conserved
```

The explicit check starts from two units and follows every reachable state of that model. The proof instead checks that initialization establishes the inductive invariant, every allowed step preserves it, and the invariant implies the safety claims. Nonnegativity of free stock matters: knowing `free + held == STOCK` alone would allow `held > STOCK` if `free` were negative. Use an installed solver supported by `spock prove` for arithmetic obligations.

## Match a partial trace

Save these three JSON lines as `sensor.jsonl`. Each publication requires a sample first, but the log doesn't mention that internal action.

```jsonl
{"state":{"published":0}}
{"action":"publish","state":{"published":1}}
{"action":"publish","state":{"published":2}}
```

```sh
spock trace examples/sensor_trace.spock sensor.jsonl --model hidden_samples
```

The trace matches with a hidden `sample` before each `publish`. Change the last reported value to `1` to see a divergence: a line naming `publish` requires that action, not an unchanged observation. The `expect` on `stale_at_start` is about model checking, not this trace.

## Check an implementation from TypeScript

For the full fresh-install loop with Vitest, Bun and Node, run `node npm/e2e/run.mjs` ([installed consumer tests](../npm/e2e/README.md)).

The [test-runner recipe](test-runners/stock-ledger.mts) sends snapshots from a fresh warehouse to `spock trace --json`, using the `conserved` model in [stock_ledger.spock](stock_ledger.spock). Both tests should pass: returning the unit matches, and losing it must exit `14` with a divergence on line 3, the cancellation. No npm dependencies are needed.

From the repository root, with `spock` on `PATH` or `SPOCK_BIN` set to a binary (for example, `./target/release/spock`):

```sh
# Node.js 22.18+ (built-in TypeScript stripping)
node --test examples/test-runners/node.test.mts
# Bun
bun test ./examples/test-runners/bun.test.mts
```
