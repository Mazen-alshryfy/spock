//! Each step of a trace names the innermost action it reaches through tail calls on `self`,
//! with its arguments after `self`, as TLC names a step by the innermost disjunct it went
//! through: not the first one `next` called, and not an action called on a state another
//! made, whose step is the other's.

mod common;

use spock_engine::{Outcome, State, Value};
use spock_ir::{ActionId, Program};

use common::{check_capped, load};

const SPEC: &str = "struct State { x: Int, y: Int }
    impl State {
        action init() -> State { State { x: 0, y: 0 } }
        action bump_x(self, by: Int) -> State { Self { ..self, x: self.x + by } }
        action bump_y(self) -> State { Self { ..self, y: self.y + 1 } }
        action group(self) -> State { any { self.bump_x(2), self.bump_y() } }
        action twice(self) -> State { let s = self.bump_y(); Self { ..s, x: s.x + 10 } }
        action reset(self, to: State) -> State { Self { ..to, y: 7 } }
        action compose(self, by: Int) -> State { let s = self.bump_y(); s.bump_x(by) }
        action origin() -> State { State { x: 50, y: 0 } }
        action far() -> State { State { x: 80, y: 0 } }
        action finish(self) -> State { State::far() }
        action detour(self) -> State { let s = self.bump_y(); s.finish() }
        action next(self) -> State {
            any {
                self.group(),
                any n in {1, 3} { self.bump_x(n) },
                self.twice(),
                self.reset(self),
                self.compose(20),
                State::origin(),
                self.detour(),
            }
        }
        fn below_three(self) -> Bool { self.x < 3 }
        fn below_ten(self) -> Bool { self.x < 10 }
        fn below_seven(self) -> Bool { self.y < 7 }
        fn below_twenty(self) -> Bool { self.x < 20 }
        fn below_fifty(self) -> Bool { self.x < 50 }
        fn below_eighty(self) -> Bool { self.x < 80 }
    }
    model three { init = State::init; next = State::next; invariants = [State::below_three]; }
    model ten { init = State::init; next = State::next; invariants = [State::below_ten]; }
    model seven { init = State::init; next = State::next; invariants = [State::below_seven]; }
    model twenty { init = State::init; next = State::next; invariants = [State::below_twenty]; }
    model fifty { init = State::init; next = State::next; invariants = [State::below_fifty]; }
    model eighty { init = State::init; next = State::next; invariants = [State::below_eighty]; }";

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
fn an_action_on_a_state_another_made_is_the_others_step() {
    // compose calls bump_x in tail position, but on bump_y's successor: the step is compose's,
    // as TLC names `A \cdot B` by the disjunct it is in.
    let (program, step) = last_step("twenty");
    assert_eq!(step.action, action(&program, "State::compose"));
    assert_eq!(step.args, [Value::Int(20)]);
    assert_eq!(step.fields, [Value::Int(20), Value::Int(1)]);
}

#[test]
fn a_tail_call_in_the_step_of_another_action_is_the_others_step() {
    // detour calls finish on bump_y's successor, and finish calls far: all of it is detour's.
    let (program, step) = last_step("eighty");
    assert_eq!(step.action, action(&program, "State::detour"));
    assert_eq!(step.fields, [Value::Int(80), Value::Int(0)]);
}

#[test]
fn a_tail_call_to_an_action_without_self_names_it() {
    let (program, step) = last_step("fifty");
    assert_eq!(step.action, action(&program, "State::origin"));
    assert_eq!(step.fields, [Value::Int(50), Value::Int(0)]);
}

#[test]
fn a_state_argument_is_decoded_as_a_struct() {
    let (program, step) = last_step("seven");
    assert_eq!(step.action, action(&program, "State::reset"));
    let initial = Value::Struct(program.state, vec![Value::Int(0), Value::Int(0)]);
    assert_eq!(step.args, [initial]);
}
