import { pinActions } from "spock-cli/pin-actions.mjs";

const search = { spec: "cache.spock", model: "evict" };
pinActions("case.json", { ...search, invariant: "State::not_full" });
pinActions("case.json", { ...search, stepProperty: "State::no_eviction" });
// @ts-expect-error A goal must name exactly one kind of check.
pinActions("case.json", search);
// @ts-expect-error A state and a transition goal are not interchangeable.
pinActions("case.json", { ...search, invariant: "State::not_full", stepProperty: "State::no_eviction" });
// @ts-expect-error Timeouts are numeric limits.
pinActions("case.json", { ...search, stepProperty: "State::no_eviction", timeoutMs: "1000" });
