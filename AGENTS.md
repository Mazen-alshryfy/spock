# spock

- Spock is a model-checking language: TLA's logic of actions in a small Rust. It reads only `.spock` files and checks them with one engine, the compiled one. It reads no TLA+; TLC appears only in the oracle.
- Integration: direct to main, in small commits. Work in a sibling worktree (`git -C main twig add -b feat/x ../feat-x HEAD`), rebase on `main`, run the checks, then `git -C main merge --ff-only feat/x`.
- Run Cargo through cargo gc: `cargo gc build`, `cargo gc test`, `cargo gc clippy`, and so on.
- Checks: `cargo gc test --workspace` and `cargo gc clippy --workspace --all-targets`. Before merging a change to the front end or the engine, check that it changes no answer: build main's `spock` too, and run `target/release/spock_oracle --baseline <main's spock>`.
- Design decisions live in `docs/rfds/`: RFD0001 (the language and the IR), RFD0002 (the cache), RFD0003 (the oracle), RFD0004 (the compiled engine), RFD0005 (refinement and `use`, a draft). Read RFD0001 before changing the language, `spock_ir` or the engine.
- Two sessions build spock in parallel. The front end (`spock_syntax`, `spock_types`, `spock_ir`, the `spock` command, `spock_oracle`, `specs/`) belongs to one and `spock_engine` to the other. `spock_ir` is their contract: announce a change to it to the other session before merging it.
- Conformance is `spock_oracle`, an external tool: it runs `spock check --json` on each port in `specs/pairs.json` and TLC on the TLA+ spec it was ported from, and compares them by RFD0003's parity rule. Run it with `target/release/spock_oracle --examples ~/Developer/github.com/tlaplus/Examples/main` after `cargo gc build --release -p spock -p spock_oracle`; it finds TLC and its modules in `~/.cache/spock/tlc-deps`, laid out as tlaplus/Examples' CI does, and says how to fetch what's missing. The TLA+ corpus is `tlaplus/Examples` (MIT).
- `crates/spock_cache` is vendored from oxc's `oxc_cache`. Keep changes to it small and list them in its README.
