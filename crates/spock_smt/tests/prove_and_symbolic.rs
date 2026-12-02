//! Integration tests for `spock_smt`: automatic inductive proofs (`prove`) and bounded
//! symbolic checking (`check_symbolic`) cross-checked against `spock_engine`.

use spock_engine::{Options as EngineOptions, Outcome as EngineOutcome, check as engine_check};
use spock_ir::Program;
use spock_smt::{
    ObligationKind, ProveOptions, ProveOutcome, SymbolicOptions, SymbolicOutcome, check_symbolic,
    prove,
};

fn load_inline(source: &str, model: Option<&str>) -> Program {
    spock_types::load_all("test.spock", source, model).expect("valid spec")
}

fn load_spec(file: &str, model: Option<&str>) -> Program {
    let path = format!("{}/../../specs/{file}", env!("CARGO_MANIFEST_DIR"));
    let source = std::fs::read_to_string(&path).expect("read spec");
    spock_types::load_all(&path, &source, model).expect("load spec")
}

#[test]
fn proves_tcommit_directly() {
    let program = load_spec("tcommit.spock", Some("three_rms"));
    let report = prove(&program, &ProveOptions::default());
    assert_eq!(report.outcome, ProveOutcome::Proved, "{report:#?}");
    assert!(report.obligations > 0);
    assert_eq!(report.proved, report.obligations);
    assert!(report.proved_total_maps.contains(&"rm_state".to_owned()), "{report:?}");
}

#[test]
fn proves_simple_allocator_without_proof_script() {
    let program = load_spec("simple_allocator.spock", None);
    let report = prove(&program, &ProveOptions::default());
    assert_eq!(report.outcome, ProveOutcome::Proved, "{report:#?}");
    assert_eq!(report.proved, report.obligations);
}

#[test]
fn proves_ewd840_safety_and_refinement() {
    let program = load_spec("ewd840.spock", Some("ring_of_3"));
    let report = prove(&program, &ProveOptions::default());
    assert_eq!(report.outcome, ProveOutcome::Proved, "{report:#?}");
    assert_eq!(report.proved, report.obligations);
    assert!(report.proved_total_maps.contains(&"active".to_owned()));
    assert!(report.proved_total_maps.contains(&"color".to_owned()));
}

#[test]
fn proves_two_phase_inductive_invariant_and_catches_weakened_invariant_with_cti() {
    let spec = r#"
type RM;
type RMState = | Working | Prepared | Committed | Aborted
type TMState = | Init | Done { committed: Bool }
type Message = | PreparedMsg { rm: RM } | Commit | Abort

struct State {
    rm_state: Map<RM, RMState>,
    tm_state: TMState,
    tm_prepared: Set<RM>,
    msgs: Set<Message>,
}

impl State {
    action init() -> State {
        State {
            rm_state: { rm -> Working for rm: RM },
            tm_state: Init,
            tm_prepared: {},
            msgs: {},
        }
    }

    action tm_rcv_prepared(self, rm: RM) -> State {
        require self.tm_state == Init && PreparedMsg { rm } in self.msgs;
        Self { ..self, tm_prepared: self.tm_prepared | {rm} }
    }

    action tm_commit(self) -> State {
        require self.tm_state == Init && all rm: RM { rm in self.tm_prepared };
        Self { ..self, tm_state: Done { committed: true }, msgs: self.msgs | {Commit} }
    }

    action tm_abort(self) -> State {
        require self.tm_state == Init;
        Self { ..self, tm_state: Done { committed: false }, msgs: self.msgs | {Abort} }
    }

    action rm_prepare(self, rm: RM) -> State {
        require self.rm_state[rm] == Working;
        Self {
            ..self,
            rm_state: self.rm_state.update(rm, Prepared),
            msgs: self.msgs | {PreparedMsg { rm }},
        }
    }

    action rm_choose_to_abort(self, rm: RM) -> State {
        require self.rm_state[rm] == Working;
        Self { ..self, rm_state: self.rm_state.update(rm, Aborted) }
    }

    action rm_rcv_commit(self, rm: RM) -> State {
        require Commit in self.msgs;
        Self { ..self, rm_state: self.rm_state.update(rm, Committed) }
    }

    action rm_rcv_abort(self, rm: RM) -> State {
        require Abort in self.msgs;
        Self { ..self, rm_state: self.rm_state.update(rm, Aborted) }
    }

    action next(self) -> State {
        any {
            self.tm_commit(),
            self.tm_abort(),
            any rm: RM {
                any {
                    self.tm_rcv_prepared(rm),
                    self.rm_prepare(rm),
                    self.rm_choose_to_abort(rm),
                    self.rm_rcv_commit(rm),
                    self.rm_rcv_abort(rm),
                }
            },
        }
    }

    fn consistent(self) -> Bool {
        all rm1: RM, rm2: RM {
            !(self.rm_state[rm1] == Aborted && self.rm_state[rm2] == Committed)
        }
    }

    fn ind_inv(self) -> Bool {
        !(Commit in self.msgs && Abort in self.msgs)
        && (self.tm_state == Init ==> !(Commit in self.msgs) && !(Abort in self.msgs))
        && (self.tm_state == Done { committed: true } ==> Commit in self.msgs)
        && (self.tm_state == Done { committed: false } ==> Abort in self.msgs)
        && all rm: RM { rm in self.tm_prepared ==> PreparedMsg { rm } in self.msgs }
        && all rm: RM { PreparedMsg { rm } in self.msgs ==> self.rm_state[rm] != Working }
        && all rm: RM { self.rm_state[rm] == Committed ==> Commit in self.msgs }
        && (Commit in self.msgs ==> all rm: RM { PreparedMsg { rm } in self.msgs })
        && all rm: RM {
            self.rm_state[rm] == Aborted ==>
                (Abort in self.msgs || !(PreparedMsg { rm } in self.msgs))
        }
    }
}

model full {
    type RM = {r1, r2, r3};
    init = State::init;
    next = State::next;
    invariants = [State::consistent];
    inductive = [State::ind_inv];
}

model weak {
    type RM = {r1, r2, r3};
    init = State::init;
    next = State::next;
    invariants = [State::consistent];
}
"#;
    let full = load_inline(spec, Some("full"));
    let ok = prove(&full, &ProveOptions::default());
    assert_eq!(ok.outcome, ProveOutcome::Proved, "{ok:#?}");

    // Without the inductive strengthening, `consistent` alone is not inductive: Z3 returns a CTI.
    let weak = load_inline(spec, Some("weak"));
    let bad = prove(&weak, &ProveOptions::default());
    assert_eq!(bad.outcome.exit_code(), 12);
    let ProveOutcome::Failed { failures } = bad.outcome else {
        panic!("expected Failed, got {:?}", bad.outcome);
    };
    assert!(!failures.is_empty());
    assert!(failures[0].cti.pre.is_some());
    assert!(failures[0].cti.post.is_some());
}

#[test]
fn catches_contradictory_assumptions_as_vacuous() {
    let spec = r#"
const N: Int;
fn bad_assume() -> Bool { N > 5 && N < 3 }
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn impossible(self) -> Bool { self.x == 999 }
}
model m {
    const N = 4;
    init = State::init;
    next = State::next;
    assumptions = [bad_assume];
    invariants = [State::impossible];
}
"#;
    let program = load_inline(spec, None);
    let report = prove(&program, &ProveOptions::default());
    let ProveOutcome::Failed { failures } = report.outcome else {
        panic!("expected vacuity failure, got {:?}", report.outcome);
    };
    assert_eq!(failures[0].kind, ObligationKind::Vacuity);
}

#[test]
fn proves_and_disproves_step_properties() {
    let spec = r#"
const ALLOW_DEC: Bool;
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action inc(self) -> State { State { x: self.x + 1 } }
    action dec(self) -> State { require ALLOW_DEC; State { x: self.x - 1 } }
    action stay(self) -> State { self }
    action next(self) -> State { any { self.inc(), self.dec(), self.stay() } }
    fn monotone(self, next: State) -> Bool { next.x > self.x }
}
model ok {
    const ALLOW_DEC = false;
    init = State::init;
    next = State::next;
    step_properties = [State::monotone];
}
model bad {
    ..ok;
    const ALLOW_DEC = true;
}
"#;
    // `stay` is a stutter so it satisfies `[][monotone]_vars`; `inc` increases `x`.
    let r = prove(&load_inline(spec, Some("ok")), &ProveOptions::default());
    assert_eq!(r.outcome, ProveOutcome::Proved, "{r:#?}");

    // `dec` violates `monotone` (exit 13).
    let r = prove(&load_inline(spec, Some("bad")), &ProveOptions::default());
    assert_eq!(r.outcome.exit_code(), 13, "{r:#?}");
    let ProveOutcome::Failed { failures } = r.outcome else {
        panic!("expected Failed, got {:?}", r.outcome);
    };
    assert_eq!(failures[0].kind, ObligationKind::StepProperty);
}

#[test]
fn symbolic_checking_matches_explicit_engine_shortest_counterexample_depths() {
    for (file, model) in [
        ("lost_update.spock", Some("two_procs")),
        ("die_hard.spock", Some("die_hard")),
        ("hanoi.spock", Some("three_disks")),
    ] {
        let program = load_spec(file, model);
        let explicit = engine_check(
            &program,
            &EngineOptions { workers: 2, progress: false, max_distinct: Some(100_000) },
        );
        let EngineOutcome::InvariantViolated { name: exp_name, trace: exp_trace } =
            explicit.outcome
        else {
            panic!("{file}: expected InvariantViolated from explicit engine");
        };
        let steps = exp_trace.len() - 1;

        // At depth `steps - 1`, no violation can exist.
        let before = check_symbolic(
            &program,
            &SymbolicOptions { depth: steps - 1, ..SymbolicOptions::default() },
        );
        assert_eq!(before.outcome, SymbolicOutcome::Ok, "{file} at depth {}", steps - 1);

        // At exact depth `steps`, symbolic checking must find the same invariant violation.
        let exact = check_symbolic(
            &program,
            &SymbolicOptions { depth: steps, ..SymbolicOptions::default() },
        );
        let SymbolicOutcome::InvariantViolated { name, trace } = exact.outcome else {
            panic!("{file} at depth {steps}: expected InvariantViolated, got {:?}", exact.outcome);
        };
        assert_eq!(name, exp_name, "{file}");
        assert_eq!(trace.len(), exp_trace.len(), "{file}");
    }
}

#[test]
fn symbolic_checking_handles_unbounded_integers() {
    let spec = r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action jump(self) -> State { State { x: self.x + 1000000 } }
    action next(self) -> State { self.jump() }
    fn small(self) -> Bool { self.x < 5000000 }
}
model m {
    init = State::init;
    next = State::next;
    invariants = [State::small];
}
"#;
    let program = load_inline(spec, None);
    let r = check_symbolic(&program, &SymbolicOptions { depth: 6, ..SymbolicOptions::default() });
    let SymbolicOutcome::InvariantViolated { name, trace } = r.outcome else {
        panic!("expected InvariantViolated, got {:?}", r.outcome);
    };
    assert_eq!(name, "State::small");
    assert_eq!(trace.len(), 6);
    assert_eq!(trace.last().unwrap().fields, vec![spock_ir::Value::Int(5_000_000)]);
}

#[test]
fn rejects_out_of_range_intermediate_expressions_in_prove() {
    let spec = r#"
struct State { s: Set<0..=3>, m: Map<0..=3, Int> }
impl State {
    action init() -> State { State { s: {0}, m: {0 -> 0} } }
    action next(self) -> State { self }
    fn len_union(self) -> Bool { (self.s | {7}).len() == self.s.len() }
    fn eq_union(self) -> Bool { (self.s | {7}) == self.s }
    fn len_update(self) -> Bool { self.m.update(9, 1).len() == self.m.len() }
    fn max_union(self) -> Bool { (self.s | {7}).max() <= 3 }
    fn sub_union(self) -> Bool { (self.s | {7}) <= {0, 1, 2, 3} }
}
model len_union { init = State::init; next = State::next; invariants = [State::len_union]; }
model eq_union { ..len_union; invariants = [State::eq_union]; }
model len_update { ..len_union; invariants = [State::len_update]; }
model max_union { ..len_union; invariants = [State::max_union]; }
model sub_union { ..len_union; invariants = [State::sub_union]; }
"#;
    for model in ["len_union", "eq_union", "len_update", "max_union", "sub_union"] {
        let program = load_inline(spec, Some(model));
        let r = prove(&program, &ProveOptions::default());
        assert!(
            matches!(r.outcome, ProveOutcome::Failed { .. }),
            "model {model} must fail, got {r:#?}"
        );
    }
}

#[test]
fn subsets_fast_path_is_sound_on_range_types() {
    let spec = r#"
type Node = 0..=3;
const NODES: Set<Node> = { n for n: Node };
struct State { s: Set<Node> }
impl State {
    action init() -> State { State { s: {0, 1} } }
    action init_any() -> State { any c in NODES.subsets() { require c.len() == 2; State { s: c } } }
    action next(self) -> State { self }
    fn has_seven(self) -> Bool { any c in self.s.subsets() { 7 in c } }
    fn ok(self) -> Bool { true }
}
model m { init = State::init; next = State::next; invariants = [State::has_seven]; }
model sym { init = State::init_any; next = State::next; invariants = [State::ok]; }
"#;
    let r = prove(&load_inline(spec, Some("m")), &ProveOptions::default());
    assert!(matches!(r.outcome, ProveOutcome::Failed { .. }), "m must fail, got {r:#?}");

    let r = check_symbolic(
        &load_inline(spec, Some("sym")),
        &SymbolicOptions { depth: 2, ..SymbolicOptions::default() },
    );
    assert_eq!(r.outcome, SymbolicOutcome::Ok, "sym must not emit spurious type violation");

    let bcast = load_spec("bcast_byz.spock", Some("four"));
    let r = check_symbolic(&bcast, &SymbolicOptions { depth: 2, ..SymbolicOptions::default() });
    assert_eq!(r.outcome, SymbolicOutcome::Ok, "bcast_byz::four must not fail spuriously");
}

#[test]
fn deterministic_choose_matches_engine_in_enabled_and_symbolic() {
    let enabled_spec = r#"
type Node;
const FIRST: Node;
struct State { s: Set<Node>, flag: Bool }
impl State {
    action init() -> State { State { s: { n for n: Node }, flag: false } }
    action act(self) -> State {
        let n = choose x in self.s { true };
        require n != FIRST;
        Self { ..self, flag: true }
    }
    action next(self) -> State { any { self.act(), Self { ..self, flag: !self.flag } } }
    fn can_act(self) -> Bool { enabled(self.act()) }
}
model m {
    type Node = {n1, n2};
    const FIRST = n1;
    init = State::init;
    next = State::next;
    invariants = [State::can_act];
}
"#;
    let r = prove(&load_inline(enabled_spec, None), &ProveOptions::default());
    assert!(
        matches!(r.outcome, ProveOutcome::Failed { .. }),
        "enabled(act) must evaluate deterministic choose, got {r:#?}"
    );

    let sym_spec = r#"
type Node;
const FIRST: Node;
struct State { s: Set<Node>, last: Option<Node> }
impl State {
    action init() -> State { State { s: { n for n: Node }, last: None } }
    action pick(self) -> State { Self { ..self, last: Some(choose x in self.s { true }) } }
    fn picks_least(self) -> Bool { self.last == None || self.last == Some(FIRST) }
}
model m {
    type Node = {n1, n2};
    const FIRST = n1;
    init = State::init;
    next = State::pick;
    invariants = [State::picks_least];
}
"#;
    let r = check_symbolic(
        &load_inline(sym_spec, None),
        &SymbolicOptions { depth: 3, ..SymbolicOptions::default() },
    );
    assert_eq!(r.outcome, SymbolicOutcome::Ok);
}

#[test]
fn symbolic_enforces_state_and_step_constraints() {
    let spec = r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { Self { x: self.x + 1 } }
    fn lt5(self) -> Bool { self.x < 5 }
    fn lt6(self) -> Bool { self.x < 6 }
    fn small_step(self, next: State) -> Bool { next.x < 5 }
}
model c5 { init = State::init; next = State::next; constraints = [State::lt5]; invariants = [State::lt5]; }
model c6 { ..c5; invariants = [State::lt6]; }
model sc5 { init = State::init; next = State::next; step_constraints = [State::small_step]; invariants = [State::lt5]; }
"#;
    let r6 = check_symbolic(
        &load_inline(spec, Some("c6")),
        &SymbolicOptions { depth: 8, ..SymbolicOptions::default() },
    );
    assert_eq!(r6.outcome, SymbolicOutcome::Ok);

    for model in ["c5", "sc5"] {
        let r = check_symbolic(
            &load_inline(spec, Some(model)),
            &SymbolicOptions { depth: 8, ..SymbolicOptions::default() },
        );
        let SymbolicOutcome::InvariantViolated { name, trace } = r.outcome else {
            panic!("{model}: expected InvariantViolated, got {:?}", r.outcome);
        };
        assert_eq!(name, "State::lt5");
        assert_eq!(trace.len(), 6);
    }
}

#[test]
fn skolems_inside_helpers_lets_quantifiers_and_comprehensions_prove_cleanly() {
    let helpers = r#"
fn least(s: Set<Int>) -> Int { s.min() }
fn pick(s: Set<Int>) -> Int { choose v in s { v > 0 } }
struct State { s: Set<Int> }
impl State {
    action init() -> State { State { s: {1, 2} } }
    action next(self) -> State { self }
    fn a(self) -> Bool { least(self.s) >= 1 }
    fn b(self) -> Bool { pick(self.s) >= 1 }
}
model a { init = State::init; next = State::next; invariants = [State::a]; }
model b { ..a; invariants = [State::b]; }
"#;
    for model in ["a", "b"] {
        let r = prove(&load_inline(helpers, Some(model)), &ProveOptions::default());
        assert_eq!(r.outcome, ProveOutcome::Proved, "helper model {model}: {r:#?}");
    }

    let binders = r#"
struct State { s: Set<Int> }
impl State {
    action init() -> State { State { s: {1, 2, 3} } }
    action next(self) -> State { self }
    fn in_quant(self) -> Bool { all x in self.s { (choose y in self.s { y >= x }) >= x } }
    fn in_let(self) -> Bool { let k = 2; (choose y in self.s { y >= k }) >= k }
    fn in_set(self) -> Bool { { (choose y in self.s { y >= x }) for x in self.s } == self.s }
}
model q { init = State::init; next = State::next; invariants = [State::in_quant]; }
model l { init = State::init; next = State::next; invariants = [State::in_let]; }
model c { init = State::init; next = State::next; invariants = [State::in_set]; }
"#;
    for model in ["q", "l", "c"] {
        let r = prove(&load_inline(binders, Some(model)), &ProveOptions::default());
        assert_eq!(r.outcome, ProveOutcome::Proved, "binder model {model}: {r:#?}");
    }
}

#[test]
fn erased_range_sorts_avoid_tuple_and_option_sort_mismatches() {
    let spec = r#"
struct State { t: (Bool, 0..=1), m: Map<Bool, 0..=3> }
impl State {
    action init() -> State { State { t: (true, 0), m: { true -> 1, false -> 2 } } }
    action next(self) -> State { Self { t: (!self.t.0, 1 - self.t.1), m: self.m.update(true, 3) } }
    fn ok(self) -> Bool { self.t.1 <= 1 }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"#;
    let r = prove(&load_inline(spec, None), &ProveOptions::default());
    assert_eq!(r.outcome, ProveOutcome::Proved, "{r:#?}");

    for (file, model) in [("alternating_bit.spock", "two_data"), ("paxos.spock", "one_acceptor")] {
        let r = check_symbolic(
            &load_spec(file, Some(model)),
            &SymbolicOptions { depth: 2, ..SymbolicOptions::default() },
        );
        assert_eq!(r.outcome, SymbolicOutcome::Ok, "{file} ({model})");
    }
}

#[test]
fn decodes_lambda_arrays_and_sorts_sets_and_maps_deterministically() {
    use spock_ir::Value;

    let spec = r#"
struct State { s: Set<Int>, m: Map<Int, Int>, n: Int }
impl State {
    action init() -> State { State { s: 0..=5, m: { k -> k * 2 for k in 0..=3 }, n: 0 } }
    action next(self) -> State { self }
    fn never(self) -> Bool { self.n == 1 }
}
model m { init = State::init; next = State::next; invariants = [State::never]; deadlock = false; }
"#;
    let r = prove(&load_inline(spec, None), &ProveOptions::default());
    let ProveOutcome::Failed { failures } = r.outcome else {
        panic!("expected Failed, got {r:#?}");
    };
    let post = failures[0].cti.post.as_ref().expect("decoded initial state");
    assert_eq!(
        post.fields[0],
        Value::Set((0..=5).map(Value::Int).collect()),
        "lambda Set<Int> must decode non-empty and sorted"
    );
    assert_eq!(
        post.fields[1],
        Value::Map((0..=3).map(|k| (Value::Int(k), Value::Int(k * 2))).collect()),
        "lambda Map<Int, Int> must decode non-empty and sorted"
    );
}

#[test]
fn not_eventually_state_property_is_disproved() {
    let spec = r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { require self.x < 3; Self { x: self.x + 1 } }
    fn never_two() -> Temporal { !eventually(|s: State| s.x == 2) }
}
model m { init = State::init; next = State::next; deadlock = false; properties = [State::never_two]; }
"#;
    let program = load_inline(spec, None);
    let r = prove(&program, &ProveOptions::default());
    assert!(matches!(r.outcome, ProveOutcome::Failed { .. }), "prove must fail: {r:#?}");

    let r = check_symbolic(&program, &SymbolicOptions { depth: 4, ..SymbolicOptions::default() });
    assert!(
        matches!(r.outcome, SymbolicOutcome::InvariantViolated { .. }),
        "symbolic must find violation: {r:#?}"
    );
}
