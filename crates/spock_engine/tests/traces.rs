//! Each step of a trace names the action whose body yielded it, with its arguments after
//! `self`: the innermost action, not the first one `next` called.

mod common;

use spock_engine::{Outcome, State, Value};
use spock_ir::{ActionId, Program};

use common::{check_capped, load};

const SPEC: &str = "struct State { x: Int, y: Int }
    impl State {
        action init() -> State { State { x: 0, y: 0 } }
        action bump_x(self, by: Int) -> State { self with { x = self.x + by } }
        action bump_y(self) -> State { self with { y = self.y + 1 } }
        action group(self) -> State { any { self.bump_x(2), self.bump_y() } }
        action twice(self) -> State { let s = self.bump_y(); s with { x = s.x + 10 } }
        action reset(self, to: State) -> State { to with { y = 7 } }
        action next(self) -> State {
            any { self.group(), any n in {1, 3} { self.bump_x(n) }, self.twice(), self.reset(self) }
        }
        fn below_three(self) -> Bool { self.x < 3 }
        fn below_ten(self) -> Bool { self.x < 10 }
        fn below_seven(self) -> Bool { self.y < 7 }
    }
    model three { init = State::init; next = State::next; invariants = [State::below_three]; }
    model ten { init = State::init; next = State::next; invariants = [State::below_ten]; }
    model seven { init = State::init; next = State::next; invariants = [State::below_seven]; }";

fn action(program: &Program, name: &str) -> Option<ActionId> {
    let i = program.actions.iter().position(|a| a.name == name).expect("the action");
    Some(ActionId(i as u32))
}

/// The last step of the trace to the violation in `model`.
fn last_step(model: &str) -> (Program, State) {
    let program = load(SPEC, model);
    let report = check_capped(&program, 1_000);
    let Outcome::InvariantViolated { trace, .. } = report.outcome else {
        panic!("not a violation: {:?}", report.outcome)
    };
    assert_eq!(trace.len(), 2, "every violation here is one step from the initial state");
    assert_eq!((trace[0].action, &trace[0].args), (None, &vec![]), "an initial state");
    (program, trace[1].clone())
}

#[test]
fn a_step_names_the_innermost_action_with_its_arguments() {
    // next -> any n in {1, 3} -> bump_x(3) makes x = 3; group -> bump_x(2) doesn't break it.
    let (program, step) = last_step("three");
    assert_eq!(step.action, action(&program, "State::bump_x"));
    assert_eq!(step.args, [Value::Int(3)]);
    assert_eq!(step.fields, [Value::Int(3), Value::Int(0)]);
}

#[test]
fn a_state_yielded_after_a_call_names_the_caller() {
    // twice binds bump_y's successor, then yields its own: the step is twice's.
    let (program, step) = last_step("ten");
    assert_eq!(step.action, action(&program, "State::twice"));
    assert_eq!(step.args, []);
    assert_eq!(step.fields, [Value::Int(10), Value::Int(1)]);
}

#[test]
fn a_state_argument_is_decoded_as_a_struct() {
    let (program, step) = last_step("seven");
    assert_eq!(step.action, action(&program, "State::reset"));
    let initial = Value::Struct(program.state, vec![Value::Int(0), Value::Int(0)]);
    assert_eq!(step.args, [initial]);
}
