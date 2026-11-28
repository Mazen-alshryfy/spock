# spock

- Integration: direct to main. Work in a sibling worktree (`git -C main twig add -b feat/x ../feat-x HEAD`), rebase on `main`, run the checks, then `git -C main merge --ff-only feat/x`.
- Run Cargo through cargo gc: `cargo gc build`, `cargo gc test`, `cargo gc clippy`, and so on.
- Checks: `cargo gc test --workspace` and `cargo gc clippy --workspace --all-targets`.
- Design decisions live in `docs/rfds/`. Read RFD0001 (prototype), RFD0004 (compiled engine) and RFD0002 (cache) before changing an engine or the cache.
- `crates/spock_cache` is vendored from oxc's `oxc_cache`. Keep changes to it small and list them in its README.
- The conformance corpus is `tlaplus/Examples` (MIT). Expected TLC numbers come from its `manifest.json` files.
