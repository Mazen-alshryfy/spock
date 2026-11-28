# spock

- Integration: direct to main. Work in a sibling worktree (`git -C main twig add -b feat/x ../feat-x HEAD`), rebase on `main`, run the checks, then `git -C main merge --ff-only feat/x`.
- Checks: `cargo test --workspace` and `cargo clippy --workspace --all-targets`.
- Design decisions live in `docs/rfds/`. Read RFD0001 (prototype) and RFD0002 (cache) before changing the engine or the cache.
- `crates/spock_cache` is vendored from oxc's `oxc_cache`. Keep changes to it small and list them in its README.
- The conformance corpus is `tlaplus/Examples` (MIT). Expected TLC numbers come from its `manifest.json` files.
