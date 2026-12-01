//! Updates (Leo's decision, 2026-11-30): `S { ..base, f: v }`, `m.update(k, v)` and
//! `s.update(i, v)` lower to one `Update` whose paths go as deep as they can, as `with`'s did,
//! so the engine writes each path in place.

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

/// The body of `a`, as JSON without its spans.
fn body(program: &Program) -> serde_json::Value {
    fn strip(v: &mut serde_json::Value) {
        match v {
            serde_json::Value::Object(map) => {
                map.remove("span");
                map.values_mut().for_each(strip);
            }
            serde_json::Value::Array(items) => items.iter_mut().for_each(strip),
            _ => {}
        }
    }
    let action = program.actions.iter().find(|a| a.name == "State::a").expect("the action");
    let mut v = serde_json::to_value(&action.body).expect("a step serializes");
    strip(&mut v);
    v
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
fn a_spread_and_update_lower_as_with_did() {
    let pairs = [
        ("self with { x = 1 }", "Self { ..self, x: 1 }"),
        ("self with { pc[p] = 1, x = 2 }", "Self { ..self, pc: self.pc.update(p, 1), x: 2 }"),
        (
            "self with { parts[p].alive = false, parts[p].faulty = true }",
            "Self { ..self, parts: self.parts.update(p, Part { ..self.parts[p], alive: false, \
             faulty: true }) }",
        ),
        (
            "self with { pc[p] = 1, pc[q] = 2 }",
            "Self { ..self, pc: self.pc.update(p, 1).update(q, 2) }",
        ),
        ("self with { log[1] = 5 }", "Self { ..self, log: self.log.update(1, 5) }"),
        ("self with { x = self.x + 1 }", "State { ..self, x: self.x + 1 }"),
    ];
    for (with, spread) in pairs {
        assert_eq!(body(&load(with)), body(&load(spread)), "{spread}");
    }
    let nested = load(
        "Self { ..self, parts: self.parts.update(p, Part { ..self.parts[p], alive: false, \
         faulty: true }) }",
    );
    assert_eq!(paths(&nested), [".2[k].0", ".2[k].1"]);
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
