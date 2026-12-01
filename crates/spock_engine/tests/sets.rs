//! A set with one element more or less, `s | {x}`, `{x} | s` and `s - {x}`, is built without
//! building `{x}`. These check what each gives, that `{x} - s` stays a difference, and that the
//! operands are still evaluated in order: each spec errs in both, and the first one's error is
//! the one reported. Every value is by hand.

mod common;

use spock_engine::{Outcome, Report, Value};

use common::{check_both, load};

/// One step from `s = {1, 3}`, `z = 0` and `n = 99999999`, setting `out` to `value`; the
/// invariant fails on the step, so the trace shows `out`.
fn check(value: &str) -> Report {
    let source = format!(
        "struct State {{ done: Bool, s: Set<Int>, out: Set<Int>, z: Int, n: Int }}
        impl State {{
            action init() -> State {{
                State {{ done: false, s: {{1, 3}}, out: {{}}, z: 0, n: 99999999 }}
            }}
            action next(self) -> State {{
                require !self.done;
                Self {{ ..self, done: true, out: {value} }}
            }}
            fn waiting(self) -> Bool {{ !self.done }}
        }}
        model m {{ init = State::init; next = State::next; invariants = [State::waiting]; }}"
    );
    check_both(&load(&source, "m"))
}

fn out(value: &str) -> Vec<i64> {
    let report = check(value);
    let Outcome::InvariantViolated { trace, .. } = &report.outcome else {
        panic!("{value}: not a violation: {:?}", report.outcome);
    };
    let Value::Set(elements) = &trace[1].fields[2] else {
        panic!("{value}: not a set: {:?}", trace[1].fields[2]);
    };
    elements
        .iter()
        .map(|e| match e {
            Value::Int(n) => *n,
            other => panic!("{value}: not an integer: {other:?}"),
        })
        .collect()
}

fn error(value: &str) -> String {
    match check(value).outcome {
        Outcome::Error { message, .. } => message,
        outcome => panic!("{value}: not an error: {outcome:?}"),
    }
}

#[test]
fn a_set_with_one_element_more_or_less() {
    assert_eq!(out("self.s | {2}"), [1, 2, 3]);
    assert_eq!(out("{2} | self.s"), [1, 2, 3]);
    assert_eq!(out("self.s | {3}"), [1, 3]);
    assert_eq!(out("{0} | {5}"), [0, 5]);
    assert_eq!(out("self.s - {3}"), [1]);
    assert_eq!(out("self.s - {2}"), [1, 3]);
}

#[test]
fn one_element_without_a_set_is_still_a_difference() {
    assert_eq!(out("{3} - self.s"), Vec::<i64>::new());
    assert_eq!(out("{2} - self.s"), [2]);
}

#[test]
fn the_operands_are_still_evaluated_in_order() {
    let zero = "computing the successors of a state: division by zero";
    let many = "computing the successors of a state: the set 0..=99999999 has more elements than spock builds";
    assert_eq!(error("{10 / self.z} | (0..=self.n)"), zero);
    assert_eq!(error("(0..=self.n) | {10 / self.z}"), many);
    assert_eq!(error("(0..=self.n) - {10 / self.z}"), many);
}
