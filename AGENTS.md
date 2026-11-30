# spock

- Spock is a model-checking language: TLA's logic of actions in a small Rust. It reads only `.spock` files and checks them with one engine, the compiled one. It reads no TLA+; TLC appears only in the oracle.
- Integration: direct to main, both sessions in `main/`, with no feature branches (Leo, 2026-11-30). Commit small and soon, each commit passing the checks, and push it: `git push origin main`. Sharing one checkout:
  - Stage only your own paths, with `git add <paths>`, never `-A` or `commit -a`, and read `git diff --cached --stat` before each commit.
  - Never stash, restore, `checkout --` or reset: they hit the other session's edits.
  - Before a gate or a timed run, look at `git status` for the other's uncommitted edits, which the gate tests too.
  - Copy a binary to `~/.cache/spock/` before timing it or using it as a baseline, since the other's build replaces `target/release/spock`.
  - Don't leave the tree broken; if you must for a while, say so.
- Run Cargo through cargo gc: `cargo gc build`, `cargo gc test`, `cargo gc clippy`, and so on.
- Dependencies: use a crate where it makes life easier, and replace our own code with one where a crate can reasonably do the job and the code isn't core domain, as Logos for the lexer. Core domain stays ours: the language's semantics, the engine and the oracle's parity rule.
- Checks: `cargo gc test --workspace` and `cargo gc clippy --workspace --all-targets`. Before committing a change to the front end or the engine, check that it changes no answer: keep a build of the last commit in `~/.cache/spock/spock-<sha>`, and run `target/release/spock_oracle --baseline <that spock>`.
- Design decisions live in `docs/rfds/`: RFD0001 (the language and the IR), RFD0002 (the cache), RFD0003 (the oracle), RFD0004 (the compiled engine), RFD0005 (refinement and `use`), RFD0006 (liveness), RFD0007 (symmetry and views), RFD0008 (trace validation). Read RFD0001 before changing the language, `spock_ir` or the engine.
- Two sessions build spock in parallel. The front end (`spock_syntax`, `spock_types`, `spock_ir`, the `spock` command in `crates/spock`, the package `spock-cli`, `spock_report`, `spock_oracle`, `specs/`) belongs to one, and `spock_engine` and `spock_trace` to the other. `spock_ir` is their contract: announce a change to it to the other session before merging it.
- Conformance is `spock_oracle`, an external tool: it runs `spock check --json` on each port in `specs/pairs.json`, and TLC and everystate (vendored in `crates/everystate`) on the TLA+ spec it was ported from, and compares them by RFD0003's parity rule. Run it with `target/release/spock_oracle --examples ~/Developer/github.com/tlaplus/Examples/main` after `cargo gc build --release -p spock-cli -p spock_oracle -p everystate`; it finds TLC and its modules in `~/.cache/spock/tlc-deps`, laid out as tlaplus/Examples' CI does, and says how to fetch what's missing. The TLA+ corpus is `tlaplus/Examples` (MIT).
- `crates/spock_cache` is vendored from oxc's `oxc_cache`. Keep changes to it small and list them in its README.
