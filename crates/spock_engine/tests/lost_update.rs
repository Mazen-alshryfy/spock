//! The lost update (RFD0001's example), checked with 1 and 4 workers. The expected numbers
//! come from a brute-force search of the same model: 13 distinct states, 15 generated, depth
//! 5, the invariant broken at depth 4, and three deadlocks there.

mod common;

use spock_engine::{Options, Outcome, Report, Value, check};
use spock_ir::{ActionId, Program};

use common::{DONE, PC, PROC, lost_update};

/// Checks `program` with 1 and 4 workers, which must give the same report. A check that runs
/// away stops with an error instead of hanging the test.
fn check_both(program: &Program) -> Report {
    assert_eq!(program.validate(), Ok(()));
    let options = |workers| Options { workers, progress: false, max_distinct: Some(10_000) };
    let one = check(program, &options(1));
    let four = check(program, &options(4));
    let summary = |r: &Report| (r.distinct, r.generated, r.depth, r.outcome.clone());
    assert_eq!(summary(&one), summary(&four), "1 and 4 workers disagree");
    one
}

fn proc_map(values: [Value; 2]) -> Value {
    let [a, b] = values;
    Value::Map(vec![(Value::Atom(PROC, 0), a), (Value::Atom(PROC, 1), b)])
}

#[test]
fn the_lost_update_breaks_its_invariant() {
    let report = check_both(&lost_update());
    let Outcome::InvariantViolated { name, trace } = &report.outcome else {
        panic!("expected a violation, got {:?}", report.outcome);
    };
    assert_eq!(name, "no_lost_update");
    assert_eq!(trace.len(), 5, "a shortest behavior: two reads, then two writes");
    let done = Value::Ctor(PC, DONE, vec![]);
    let last = &trace[4];
    assert_eq!(last.fields[0], Value::Int(1), "both wrote 0 + 1");
    assert_eq!(last.fields[1], proc_map([done.clone(), done]));
    assert_eq!(last.fields[2], proc_map([Value::Int(0), Value::Int(0)]));
    assert_eq!(trace[0].fields[0], Value::Int(0));
    // Both processes read 0 before either writes. The actions are `read` (1) and `write` (2).
    let actions: Vec<Option<ActionId>> = trace.iter().map(|s| s.action).collect();
    let (read, write) = (Some(ActionId(1)), Some(ActionId(2)));
    assert_eq!(actions, [None, read, read, write, write]);
}

#[test]
fn without_its_invariant_it_has_13_states() {
    let mut program = lost_update();
    program.model.invariants.clear();
    program.model.deadlock = false;
    let report = check_both(&program);
    assert_eq!(report.outcome, Outcome::Ok);
    assert_eq!((report.distinct, report.generated, report.depth), (13, 15, 5));
}

#[test]
fn when_both_are_done_it_deadlocks() {
    let mut program = lost_update();
    program.model.invariants.clear();
    let report = check_both(&program);
    let Outcome::Deadlock { trace } = &report.outcome else {
        panic!("expected a deadlock, got {:?}", report.outcome);
    };
    assert_eq!(trace.len(), 5);
    // Each step names the action that took it: each process reads, then writes.
    let actions: Vec<Option<ActionId>> = trace.iter().map(|s| s.action).collect();
    assert_eq!(actions[0], None, "an initial state has no action");
    let count = |a| actions.iter().filter(|x| **x == Some(ActionId(a))).count();
    assert_eq!((count(1), count(2)), (2, 2), "two reads and two writes: {actions:?}");
}
