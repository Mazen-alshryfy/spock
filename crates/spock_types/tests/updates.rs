//! Updates (Leo's decision, 2026-11-30): `S { ..base, f: v }`, `m.update(k, v)` and
//! `s.update(i, v)` lower to one `Update` whose paths go as deep as they can, so the engine
//! writes each path in place.

use spock_ir::{Program, Step};

const SPEC: &str = "type Proc;

struct Part { alive: Bool, faulty: Bool, n: Int }

struct State { x: Int, pc: Map<Proc, Int>, parts: Map<Proc, Part>, log: Seq<Int> }

impl State {
    action init() -> State {
        let part = Part { alive: true, faulty: false, n: 0 };
        State { x: 0, pc: { p -> 0 for p: Proc }, parts: { p -> part for p: Proc }, log: [0, 0] }
    }

    action a(self, p: Proc, q: Proc) -> State {
        BODY
    }

    action next(self) -> State {
        any p: Proc, q: Proc { self.a(p, q) }
    }
}

model m {
    type Proc = {p1, p2};
    init = State::init;
    next = State::next;
}
";

fn load(body: &str) -> Program {
    let source = SPEC.replace("BODY", body);
    spock_types::load("updates.spock", &source, None)
        .unwrap_or_else(|e| panic!("{body}: {}", e.message))
}

/// The paths of the update `a` yields, as field and index steps: `parts[p].alive`.
fn paths(program: &Program) -> Vec<String> {
    let action = program.actions.iter().find(|a| a.name == "State::a").expect("the action");
    let Step::Yield(e) = &action.body else { panic!("{:?}", action.body) };
    let spock_ir::ExprKind::Update { updates, .. } = &e.kind else { panic!("{e:?}") };
    updates
        .iter()
        .map(|(path, value)| {
            let steps: Vec<String> = path
                .iter()
                .map(|step| match step {
                    spock_ir::PathStep::Field(i) => format!(".{i}"),
                    spock_ir::PathStep::Component(i) => format!(".{i}"),
                    spock_ir::PathStep::Index(_) => "[k]".to_owned(),
                })
                .collect();
            let whole = matches!(value.kind, spock_ir::ExprKind::Update { .. });
            format!("{}{}", steps.concat(), if whole { " = update" } else { "" })
        })
        .collect()
}

#[test]
fn a_spread_and_updates_lower_to_one_update_of_paths() {
    let cases: [(&str, &[&str]); 6] = [
        ("Self { ..self, x: 1 }", &[".0"]),
        ("State { ..self, x: self.x + 1 }", &[".0"]),
        ("Self { ..self, pc: self.pc.update(p, 1), x: 2 }", &[".1[k]", ".0"]),
        (
            "Self { ..self, parts: self.parts.update(p, Part { ..self.parts[p], alive: false, \
             faulty: true }) }",
            &[".2[k].0", ".2[k].1"],
        ),
        ("Self { ..self, pc: self.pc.update(p, 1).update(q, 2) }", &[".1[k]", ".1[k]"]),
        ("Self { ..self, log: self.log.update(1, 5) }", &[".3[k]"]),
    ];
    for (update, expected) in cases {
        assert_eq!(paths(&load(update)), expected, "{update}");
    }
}

#[test]
fn self_with_is_no_update() {
    let err = spock_types::load("u.spock", &SPEC.replace("BODY", "self with { x = 1 }"), None)
        .expect_err("`with` is gone");
    assert_eq!(err.message, "expected `}`, found `with`");
}

#[test]
fn an_update_that_reads_a_place_an_earlier_step_wrote_stays_whole() {
    // When p == q, `self.parts[q]` is what q had before p's update: the second step writes all
    // of `parts[q]`, from that, and doesn't change only its `n`.
    let program = load(
        "Self { ..self, parts: self.parts.update(p, Part { ..self.parts[p], n: 1 })
            .update(q, Part { ..self.parts[q], n: 2 }) }",
    );
    assert_eq!(paths(&program), [".2[k].2", ".2[k] = update"]);
    // A part of another field is no earlier write of this one.
    let program = load(
        "Self { ..self, pc: self.pc.update(p, 1), parts: self.parts.update(p, Part { \
         ..self.parts[p], n: 2 }) }",
    );
    assert_eq!(paths(&program), [".1[k]", ".2[k].2"]);
}

#[test]
fn a_spread_needs_its_base_first_and_self_an_impl() {
    let err = spock_types::load("u.spock", &SPEC.replace("BODY", "Self { x: 1, ..self }"), None)
        .expect_err("the base comes first");
    assert!(err.message.contains("`..base` comes first: `S { ..base, f: e }`"), "{}", err.message);
    let source = SPEC
        .replace("model m {", "fn zero(s: State) -> State { Self { ..s, x: 0 } }\n\nmodel m {")
        .replace("BODY", "self");
    let err = spock_types::load("u.spock", &source, None).expect_err("no impl");
    assert!(err.message.contains("`Self` is the type of an `impl`"), "{}", err.message);
    let err = spock_types::load("u.spock", &SPEC.replace("BODY", "State { x: 1 }"), None)
        .expect_err("fields are missing");
    assert!(
        err.message.contains("or `..base` for the rest: `State { ..base, f: e }`"),
        "{}",
        err.message
    );
}
