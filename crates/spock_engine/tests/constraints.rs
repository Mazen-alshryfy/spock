//! Constraints bound the search as TLC's do (RFD0001): a state that fails a constraint, an
//! initial state included, is still checked (its types, the invariants, and the step
//! properties of the step into it) but isn't counted or explored. A step that fails a step
//! constraint is treated the same way. Step properties hold on every step found, into new,
//! seen or excluded states. Deadlock is judged before constraints.
//!
//! The expected answers are TLC's (2026.11.28, one worker) on the same models in TLA+:
//! `Init == x = 0`, `InitTwo == x \in {0, 5}`, `Next == x' = x + 1`,
//! `Wrap == x' = (x + 1) % 3`, with the configs named after each model.

mod common;

use spock_engine::{Outcome, Report};

use common::{check_capped, load};

const SPEC: &str = "struct State { x: Int }
    impl State {
        action init() -> State { State { x: 0 } }
        action init_two() -> State { let x = one_of({0, 5}); State { x } }
        action next(self) -> State { Self { ..self, x: self.x + 1 } }
        action wrap(self) -> State { Self { ..self, x: (self.x + 1) % 3 } }
        fn inv(self) -> Bool { self.x < 3 }
        fn step_below(self, next: State) -> Bool { next.x < 3 }
        fn step_not_zero(self, next: State) -> Bool { next.x != 0 }
    }
    model state {
        init = State::init; next = State::next;
        constraints = [State::inv]; invariants = [State::inv];
    }
    model init {
        init = State::init_two; next = State::next;
        constraints = [State::inv]; invariants = [State::inv];
    }
    model step_constrained {
        init = State::init; next = State::next;
        step_constraints = [State::step_below]; invariants = [State::inv];
    }
    model stepprop {
        init = State::init; next = State::next;
        constraints = [State::inv]; step_properties = [State::step_below];
    }
    model action_step {
        init = State::init; next = State::next;
        step_constraints = [State::step_below]; step_properties = [State::step_below];
    }
    model seen { init = State::init; next = State::wrap; step_properties = [State::step_not_zero]; }
    model init_step {
        init = State::init_two; next = State::next;
        constraints = [State::inv]; step_properties = [State::step_below];
    }";

fn check_model(model: &str) -> Report {
    check_capped(&load(SPEC, model), 1_000)
}

/// The violation's kind, name and trace length, with the distinct states and depth.
fn violation(report: &Report) -> (&str, &str, usize, u64, u32) {
    let (kind, name, trace) = match &report.outcome {
        Outcome::InvariantViolated { name, trace } => ("invariant", name, trace),
        Outcome::PropertyViolated { name, trace } => ("step property", name, trace),
        outcome => panic!("not a violation: {outcome:?}"),
    };
    (kind, name, trace.len(), report.distinct, report.depth)
}

#[test]
fn a_state_outside_the_constraints_is_checked_but_not_counted() {
    // TLC: Inv violated at x = 3, a trace of 4 states; 3 distinct states, depth 3.
    let report = check_model("state");
    assert_eq!(violation(&report), ("invariant", "State::inv", 4, 3, 3));
}

#[test]
fn an_initial_state_outside_the_constraints_is_checked() {
    // TLC: "Invariant Inv is violated by the initial state: x = 5".
    let report = check_model("init");
    assert_eq!(violation(&report).2, 1);
    let Outcome::InvariantViolated { trace, .. } = &report.outcome else { unreachable!() };
    assert_eq!(trace[0].fields, [spock_engine::Value::Int(5)]);
}

#[test]
fn a_step_outside_the_step_constraints_has_its_successor_checked() {
    // TLC (ACTION_CONSTRAINT x' < 3, INVARIANT x < 3): a trace of 4; 3 distinct, depth 3.
    let report = check_model("step_constrained");
    assert_eq!(violation(&report), ("invariant", "State::inv", 4, 3, 3));
}

#[test]
fn a_step_into_a_state_outside_the_constraints_is_checked() {
    // TLC (CONSTRAINT x < 3, PROPERTY [][x' < 3]_x): the step 2 -> 3; a trace of 4.
    let report = check_model("stepprop");
    assert_eq!(violation(&report), ("step property", "State::step_below", 4, 3, 3));
}

#[test]
fn a_step_outside_the_step_constraints_is_checked() {
    // TLC (ACTION_CONSTRAINT x' < 3, PROPERTY [][x' < 3]_x): a trace of 4.
    let report = check_model("action_step");
    assert_eq!(violation(&report), ("step property", "State::step_below", 4, 3, 3));
}

#[test]
fn a_step_into_a_state_already_seen_is_checked() {
    // TLC (Wrap, PROPERTY [][x' # 0]_x): the step 2 -> 0; a trace of 4; 3 distinct, depth 3.
    let report = check_model("seen");
    assert_eq!(violation(&report), ("step property", "State::step_not_zero", 4, 3, 3));
}

#[test]
fn an_initial_state_outside_the_constraints_is_not_counted() {
    // TLC: "2 states generated, with 1 of them distinct", then the step 2 -> 3 breaks the
    // property: a trace of 4; 3 distinct, depth 3.
    let report = check_model("init_step");
    assert_eq!(violation(&report), ("step property", "State::step_below", 4, 3, 3));
}

#[test]
fn a_state_outside_the_constraints_has_its_ranges_checked() {
    let source = "struct State { x: 0..3 }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { Self { ..self, x: self.x + 1 } }
            fn small(self) -> Bool { self.x < 3 }
        }
        model m { init = State::init; next = State::next; constraints = [State::small]; }";
    let report = check_capped(&load(source, "m"), 1_000);
    assert_eq!(violation(&report), ("invariant", "State.x: 0..=2", 4, 3, 3));
}

#[test]
fn a_state_whose_successors_the_constraints_exclude_is_not_a_deadlock() {
    // x = 2's only successor is excluded, but it has one before constraints.
    let source = "struct State { x: Int }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { Self { ..self, x: self.x + 1 } }
            fn small(self) -> Bool { self.x < 3 }
        }
        model m { init = State::init; next = State::next; constraints = [State::small]; }";
    let report = check_capped(&load(source, "m"), 1_000);
    assert_eq!((report.distinct, report.depth, &report.outcome), (3, 3, &Outcome::Ok));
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
