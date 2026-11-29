//! RFD0001: "a successor that fails [a constraint] isn't reached, so it isn't counted, checked
//! or explored. A step constraint removes the steps that fail it in the same way." A state
//! whose successors all fail one isn't a deadlock: deadlock is "before constraints".

mod common;

use spock_engine::{Outcome, Report};

use common::{check_capped, load};

/// x counts up from 0 without bound; `model` adds the checks and constraints named.
fn counter(fns: &str, model: &str) -> Report {
    let source = format!(
        "struct State {{ x: Int }}
        impl State {{
            action init() -> State {{ State {{ x: 0 }} }}
            action next(self) -> State {{ self with {{ x = self.x + 1 }} }}
            {fns}
        }}
        model m {{ init = State::init; next = State::next; {model} }}"
    );
    check_capped(&load(&source, "m"), 1_000)
}

#[test]
fn a_successor_outside_the_constraints_is_not_reached_or_checked() {
    // x = 2 breaks the invariant, but the constraint excludes it: TLC would report it.
    let report = counter(
        "fn small(self) -> Bool { self.x < 2 } fn below_two(self) -> Bool { self.x < 2 }",
        "constraints = [State::small]; invariants = [State::below_two];",
    );
    assert_eq!((report.distinct, report.depth, &report.outcome), (2, 2, &Outcome::Ok));
    assert_eq!(report.generated, 3, "x = 2 is generated, though not reached");
}

#[test]
fn a_successor_outside_the_constraints_has_its_ranges_unchecked() {
    let source = "struct State { x: 0..2 }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { self with { x = self.x + 1 } }
            fn small(self) -> Bool { self.x < 2 }
        }
        model m { init = State::init; next = State::next; constraints = [State::small]; }";
    let report = check_capped(&load(source, "m"), 1_000);
    assert_eq!((report.distinct, report.depth, &report.outcome), (2, 2, &Outcome::Ok));
}

#[test]
fn a_step_outside_the_step_constraints_is_not_taken_or_checked() {
    let report = counter(
        "fn slow(self, next: State) -> Bool { next.x < 2 } fn below_two(self, next: State) -> Bool { next.x < 2 }",
        "step_constraints = [State::slow]; step_properties = [State::below_two];",
    );
    assert_eq!((report.distinct, report.depth, &report.outcome), (2, 2, &Outcome::Ok));
}

#[test]
fn a_state_whose_successors_the_constraints_exclude_is_not_a_deadlock() {
    // x = 1's only successor is excluded, but it has one before constraints.
    let report = counter("fn small(self) -> Bool { self.x < 2 }", "constraints = [State::small];");
    assert_eq!(report.outcome, Outcome::Ok);
}

#[test]
fn an_error_computing_the_initial_states_is_at_depth_zero() {
    let source = "struct State { x: Int }
        impl State {
            action init() -> State { State { x: 1 / 0 } }
            action next(self) -> State { self }
        }
        model m { init = State::init; next = State::next; }";
    let report = check_capped(&load(source, "m"), 1_000);
    assert!(matches!(report.outcome, Outcome::Error { .. }), "{:?}", report.outcome);
    assert_eq!((report.distinct, report.depth), (0, 0));
}
