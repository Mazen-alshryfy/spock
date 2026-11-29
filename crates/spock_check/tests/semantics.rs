//! TLC's semantics, one rule per test. Every expected number is what TLC 2.19 reports for
//! the same spec with one worker. The compiled engine (RFD0004) checks every model too, and
//! must agree with the interpreter.

use spock_check::{Options, Outcome, Report, check};
use spock_eval::Model;

/// Checks `module` with `config`, written to a fresh directory.
fn run(module: &str, config: &str, workers: usize) -> Report {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let name = module.split_whitespace().nth(2).expect("---- MODULE Name ----");
    let spec = dir.path().join(format!("{name}.tla"));
    let cfg = dir.path().join(format!("{name}.cfg"));
    std::fs::write(&spec, module).expect("the spec is written");
    std::fs::write(&cfg, config).expect("the config is written");
    let model = Model::load_files(&spec, Some(&cfg)).unwrap_or_else(|err| panic!("{err}"));
    check_both(&model, &Options { workers, ..Options::default() })
}

/// Checks the first of `modules` with `config`, all written to a fresh directory.
fn run_modules(modules: &[&str], config: &str) -> Report {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let mut spec = None;
    for module in modules {
        let name = module.split_whitespace().nth(2).expect("---- MODULE Name ----");
        let path = dir.path().join(format!("{name}.tla"));
        std::fs::write(&path, module).expect("the module is written");
        spec.get_or_insert(path);
    }
    let spec = spec.expect("a module");
    let cfg = spec.with_extension("cfg");
    std::fs::write(&cfg, config).expect("the config is written");
    let model = Model::load_files(&spec, Some(&cfg)).unwrap_or_else(|err| panic!("{err}"));
    check_both(&model, &Options { workers: 1, ..Options::default() })
}

/// Checks `model` with the interpreter, and with the compiled engine if it supports the
/// model. They must agree on what TLC parity asks of spock: the verdict, the distinct states,
/// the depth and the length of the behavior reported. Returns the interpreter's report.
fn check_both(model: &Model, options: &Options) -> Report {
    let report = check(model, options);
    if let Ok(compiled) = spock_engine::check(model, options) {
        assert_eq!(parity(&compiled), parity(&report), "the compiled engine disagrees");
    }
    report
}

/// The verdict, the distinct states, the depth, and the length of the behavior reported.
fn parity(report: &Report) -> (String, u64, u32, usize) {
    let (verdict, trace) = match &report.outcome {
        Outcome::Ok => ("ok".to_string(), &[][..]),
        Outcome::AssumptionFalse { name } => (format!("assumption {name}"), &[][..]),
        Outcome::InvariantViolated { name, trace } => (format!("invariant {name}"), &trace[..]),
        Outcome::PropertyViolated { name, trace } => (format!("property {name}"), &trace[..]),
        Outcome::Deadlock { trace } => ("deadlock".to_string(), &trace[..]),
        Outcome::Error { message, trace } => (format!("error: {message}"), &trace[..]),
    };
    (verdict, report.distinct, report.depth, trace.len())
}

fn counts(report: &Report) -> (u64, u64, u32) {
    (report.distinct, report.generated, report.depth)
}

const FAST_PATH: &str = r"---- MODULE FastPath ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Late == x' = (x + 1) % 3 /\ y' = y /\ (TRUE \/ TRUE)
Early == (TRUE \/ TRUE) /\ x' = (x + 1) % 3 /\ y' = y
====";

#[test]
fn once_every_variable_is_assigned_the_rest_of_an_action_is_one_guard() {
    assert_eq!(counts(&run(FAST_PATH, "INIT Init\nNEXT Late", 1)), (3, 4, 3));
    assert_eq!(counts(&run(FAST_PATH, "INIT Init\nNEXT Early", 1)), (3, 7, 3));
}

const CONSTRAINED: &str = r"---- MODULE Constrained ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Small == x < 3
Below5 == x < 5
Below3 == x < 3
====";

#[test]
fn a_constraint_stops_exploring_but_not_checking() {
    let ok = run(CONSTRAINED, "INIT Init\nNEXT Next\nCONSTRAINT Small\nINVARIANT Below5", 1);
    assert!(matches!(ok.outcome, Outcome::Ok), "{:?}", ok.outcome);
    assert_eq!(counts(&ok), (3, 4, 3));

    let bad = run(CONSTRAINED, "INIT Init\nNEXT Next\nCONSTRAINT Small\nINVARIANT Below3", 1);
    let Outcome::InvariantViolated { name, trace } = &bad.outcome else {
        panic!("expected a violation, found {:?}", bad.outcome);
    };
    assert_eq!((name.as_str(), trace.len()), ("Below3", 4));
    assert_eq!((bad.distinct, bad.generated), (3, 4));
}

const STUCK: &str = r"---- MODULE Stuck ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == x < 3 /\ x' = x + 1
CanMove == ENABLED Next \/ x = 3
====";

#[test]
fn a_state_without_successors_is_a_deadlock_reached_by_a_shortest_behavior() {
    let report = run(STUCK, "INIT Init\nNEXT Next", 1);
    let Outcome::Deadlock { trace } = &report.outcome else {
        panic!("expected a deadlock, found {:?}", report.outcome);
    };
    let xs: Vec<String> = trace.iter().map(|state| state[0].to_string()).collect();
    assert_eq!(xs, ["1", "2", "3"]);
    assert_eq!((report.distinct, report.generated), (4, 5));
}

#[test]
fn enabled_asks_whether_an_action_can_take_a_step() {
    let report = run(STUCK, "INIT Init\nNEXT Next\nINVARIANT CanMove\nCHECK_DEADLOCK FALSE", 1);
    assert!(matches!(report.outcome, Outcome::Ok), "{:?}", report.outcome);
    assert_eq!(counts(&report), (4, 5, 3));
}

const LAZY: &str = r"---- MODULE Lazy ----
EXTENDS Naturals
CONSTANT N
ASSUME N \in Nat \ {0}
ASSUME [a |-> N] \in [a : {n \in Nat : n > 0}]
VARIABLE x
Init == x \in 1..N
Next == \A i \in {1, 2} : x' = (x + i) % N \/ x' = x
====";

#[test]
fn infinite_sets_have_members_and_forall_is_a_conjunction_of_actions() {
    let report = run(LAZY, "CONSTANT N = 3\nINIT Init\nNEXT Next", 1);
    assert!(matches!(report.outcome, Outcome::Ok), "{:?}", report.outcome);
    assert_eq!(counts(&report), (3, 6, 1));
    let false_assumption = run(LAZY, "CONSTANT N = 0\nINIT Init\nNEXT Next", 1);
    assert!(matches!(false_assumption.outcome, Outcome::AssumptionFalse { .. }));
}

const DIE_HARD: &str = r"---- MODULE DieHard ----
EXTENDS Naturals
VARIABLES big, small
Min(m, n) == IF m < n THEN m ELSE n
Init == big = 0 /\ small = 0
FillSmall == small' = 3 /\ big' = big
FillBig == big' = 5 /\ small' = small
EmptySmall == small' = 0 /\ big' = big
EmptyBig == big' = 0 /\ small' = small
SmallToBig == big' = Min(big + small, 5) /\ small' = small - (big' - big)
BigToSmall == small' = Min(big + small, 3) /\ big' = big - (small' - small)
Next == FillSmall \/ FillBig \/ EmptySmall \/ EmptyBig \/ SmallToBig \/ BigToSmall
NotSolved == big # 4
====";

#[test]
fn the_reported_behavior_is_the_same_with_any_number_of_workers() {
    let config = "INIT Init\nNEXT Next\nINVARIANT NotSolved";
    let one = run(DIE_HARD, config, 1);
    let many = run(DIE_HARD, config, 8);
    let (Outcome::InvariantViolated { trace: a, .. }, Outcome::InvariantViolated { trace: b, .. }) =
        (&one.outcome, &many.outcome)
    else {
        panic!("expected violations, found {:?} and {:?}", one.outcome, many.outcome);
    };
    assert_eq!(a.len(), 7);
    assert_eq!(a, b);
    assert_eq!(counts(&one), counts(&many));
}

const IMPLICIT: &str = r"---- MODULE Implicit ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Explicit == x < 3 /\ x' = x + 1 /\ UNCHANGED y
Implicit == x < 3 /\ x' = x + 1
====";

#[test]
fn a_variable_an_action_doesnt_assign_keeps_its_value() {
    let explicit = run(IMPLICIT, "INIT Init\nNEXT Explicit\nCHECK_DEADLOCK FALSE", 1);
    let implicit = run(IMPLICIT, "INIT Init\nNEXT Implicit\nCHECK_DEADLOCK FALSE", 1);
    assert_eq!(counts(&implicit), counts(&explicit));
    assert_eq!(counts(&implicit), (4, 4, 4));
}

const REMEMBERED: &str = r"---- MODULE Remembered ----
EXTENDS Naturals
VARIABLE x
Double == 2 * x
Change(e) == e' - e
Init == x = 0
Next == x' = (x + 1) % 4
Spec == Init /\ [][Next]_x
Steps == [][Double' - Double = 2 \/ Double' = 0]_x
ArgSteps == [][Change(Double) = 2 \/ Double' = 0]_x
Same == [][Double' = Double]_x
====";

/// Values are remembered within a step (RFD0001): `Double` and `Double'`, and an argument
/// used primed and unprimed, are each evaluated in their own state, in every step.
#[test]
fn a_remembered_value_is_never_used_in_other_states() {
    let ok = run(REMEMBERED, "SPECIFICATION Spec\nPROPERTY Steps ArgSteps", 1);
    assert!(matches!(ok.outcome, Outcome::Ok), "{:?}", ok.outcome);
    assert_eq!(counts(&ok), (4, 5, 4));
}

/// TLC finds a new state before it checks the step's implied actions, so the state of a step
/// that violates one counts as distinct.
#[test]
fn a_step_that_violates_a_property_still_finds_its_state() {
    let same = run(REMEMBERED, "SPECIFICATION Spec\nPROPERTY Same", 1);
    let Outcome::PropertyViolated { name, trace } = &same.outcome else {
        panic!("expected a violation, found {:?}", same.outcome);
    };
    assert_eq!((name.as_str(), trace.len()), ("Same", 2));
    assert_eq!((same.distinct, same.generated), (2, 2));
}

const BUILDING: &str = r"---- MODULE Building ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Twice == 2 * x
Moved == x' - x
Step(e) == \/ x' = x + 1 /\ y' = e
           \/ x' = x + 2 /\ y' = e
NextArg == x < 4 /\ Step(x' - x + Twice - Twice)
NextOp == x < 4 /\ \/ x' = x + 1 /\ y' = Moved + Twice - Twice
                   \/ x' = x + 2 /\ y' = Moved + Twice - Twice
====";

/// While successors are found, what reads only the current state, as `Twice`, is
/// remembered for it, and what reads the next state, as `Moved` or the argument `x' - x`,
/// is computed in each branch, where `x'` differs.
#[test]
fn what_reads_the_state_being_built_is_never_remembered() {
    let arg = run(BUILDING, "INIT Init\nNEXT NextArg\nCHECK_DEADLOCK FALSE", 1);
    assert_eq!(counts(&arg), (9, 13, 4));
    let op = run(BUILDING, "INIT Init\nNEXT NextOp\nCHECK_DEADLOCK FALSE", 1);
    assert_eq!(counts(&op), (9, 13, 4));
}

const SYMMETRIC: &str = r"---- MODULE Symmetric ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANT P
VARIABLE owner
Init == owner = {}
Next == \E p \in P : p \notin owner /\ owner' = owner \cup {p}
Perms == Permutations(P)
Parity == Cardinality(owner) % 2
====";

/// With SYMMETRY, states a permutation relates are found once; with VIEW, states with the
/// same view. TLC still explores, and counts the successors of, the state it found.
#[test]
fn symmetry_and_view_find_one_state_for_each_class() {
    let model = "CONSTANT P = {p1, p2, p3}\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE";
    assert_eq!(counts(&run(SYMMETRIC, model, 1)), (8, 13, 4));
    assert_eq!(counts(&run(SYMMETRIC, &format!("{model}\nSYMMETRY Perms"), 1)), (4, 7, 4));
    assert_eq!(counts(&run(SYMMETRIC, &format!("{model}\nVIEW Parity"), 1)), (2, 6, 2));
}

const OUTER: &str = r"---- MODULE Outer ----
EXTENDS Naturals, Sequences
VARIABLE s
Short(S) == UNION {[1..n -> S] : n \in 0..2}
INSTANCE Inner
Typed == s \in UNION {[1..1 -> Nat]} \/ Len(s) # 1
====";

const INNER: &str = r"---- MODULE Inner ----
EXTENDS Sequences
VARIABLE s
Init == s \in Seq({1})
Next == UNCHANGED s
====";

/// `Seq <- Short` overrides the definition, so it holds in the instance of Inner too, and
/// membership in `UNION {[1..1 -> Nat]}` is decided without enumerating `Nat`.
#[test]
fn an_overridden_builtin_is_overridden_in_instances() {
    let report = run_modules(
        &[OUTER, INNER],
        "INIT Init\nNEXT Next\nCONSTANT Seq <- Short\nINVARIANT Typed",
    );
    assert!(matches!(report.outcome, Outcome::Ok), "{:?}", report.outcome);
    assert_eq!(counts(&report), (3, 6, 1));
}

const CHAIN: &str = r"---- MODULE Chain ----
EXTENDS Naturals
VARIABLE x
Double(n) == 2 * n
INSTANCE Middle
====";

const MIDDLE: &str = r"---- MODULE Middle ----
CONSTANT Double(_)
VARIABLE x
INSTANCE Bottom
====";

const BOTTOM: &str = r"---- MODULE Bottom ----
EXTENDS Naturals
CONSTANT Double(_)
VARIABLE x
Init == x = 1
Next == x < 8 /\ x' = Double(x)
====";

/// An operator constant of an instance inside an instance stands for what the outer
/// instance's constant stands for, here Chain's definition.
#[test]
fn an_operator_constant_is_substituted_through_nested_instances() {
    let report =
        run_modules(&[CHAIN, MIDDLE, BOTTOM], "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE");
    assert_eq!(counts(&report), (4, 4, 4));
}

/// TLC walks the body of a function it hasn't built when a predicate applies it, so each way
/// the body holds is a state, where it tests a built function once (`Tool.getNextStates` and
/// `getInitStates`, `OPCODE_fa`). A step keeps functions lazy; initial states and constant
/// definitions build each one that isn't recursive and has enumerated domains.
#[test]
fn applying_a_function_tlc_has_not_built_walks_its_body() {
    // (name, definitions, the conjunct in Next, the initial predicate, TLC's counts)
    let cases = [
        (
            "LetRec",
            r"Ok(n) == LET f[k \in 0..n] == IF k = 0 THEN TRUE ELSE f[k-1] \/ f[k-1] IN f[n]",
            "Ok(x)",
            "x = 0",
            (3, 4, 3),
        ),
        (
            "LetPlain",
            r"Ok(n) == LET g[k \in 0..2] == k = n \/ k = n IN g[n]",
            "Ok(x)",
            "x = 0",
            (3, 5, 3),
        ),
        ("Literal", "", r"[k \in 0..2 |-> k = k \/ k = k][x]", "x = 0", (3, 5, 3)),
        ("ConstInterval", r"c[k \in 0..2] == k = k \/ k = k", "c[x]", "x = 0", (3, 3, 3)),
        ("ConstNat", r"d[k \in Nat] == k = k \/ k = k", "d[x]", "x = 0", (3, 5, 3)),
        (
            "ConstRec",
            r"r[k \in 0..2] == IF k = 0 THEN TRUE ELSE r[k-1] \/ r[k-1]",
            "r[x]",
            "x = 0",
            (3, 4, 3),
        ),
        ("ConstOp", r"K == [k \in 0..2 |-> k = k \/ k = k]", "K[x]", "x = 0", (3, 3, 3)),
        ("EvalNat", "", r"(IF [k \in Nat |-> k >= 0][x] THEN TRUE ELSE FALSE)", "x = 0", (3, 3, 3)),
        (
            "InitInterval",
            "",
            "TRUE",
            r"x \in 1..1 /\ [k \in 0..2 |-> k = k \/ k = k][x]",
            (2, 2, 2),
        ),
        ("InitNat", "", "TRUE", r"x \in 1..1 /\ [k \in Nat |-> k = k \/ k = k][x]", (2, 3, 2)),
        (
            "InitLet",
            "",
            "TRUE",
            r"x \in 1..1 /\ (LET g[k \in 0..2] == k = k \/ k = k IN g[x])",
            (2, 2, 2),
        ),
    ];
    for (name, defs, test, init, expected) in cases {
        let module = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLES x, y\n{defs}\n\
             Init == {init} /\\ y = 0\nNext == x < 2 /\\ {test} /\\ x' = x + 1 /\\ y' = y\n===="
        );
        let report = run_modules(&[&module], "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE");
        assert!(matches!(report.outcome, Outcome::Ok), "{name}: {:?}", report.outcome);
        assert_eq!(counts(&report), expected, "{name}");
    }
}

/// TLC takes a module it finds nowhere else from the spec's file, which may hold more modules
/// after the spec's own (`FileUtil.createNamedInputStream`, `MonolithSpecExtractor.module`).
#[test]
fn a_module_can_follow_the_spec_in_its_file() {
    let file = r"---- MODULE Two ----
EXTENDS Helper
VARIABLE x
Init == x = Start
Next == x < 3 /\ x' = x + 1
====
---- MODULE Helper ----
EXTENDS Naturals
Start == 1
====";
    let report = run_modules(&[file], "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE");
    assert_eq!(counts(&report), (3, 3, 3));
}

/// `LET I == INSTANCE M` is the instance it would be where the `LET` is: its substitutions,
/// explicit or implicit, can't use the `LET`'s bound names, which TLA+ doesn't let shadow.
#[test]
fn an_instance_can_be_a_let_definition() {
    let spec = r"---- MODULE LetInst ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == LET I == INSTANCE Step WITH limit <- 2 IN I!Advance
====";
    let step = r"---- MODULE Step ----
EXTENDS Naturals
CONSTANT limit
VARIABLE x
Advance == x < limit /\ x' = x + 1
====";
    let report = run_modules(&[spec, step], "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE");
    assert_eq!(counts(&report), (3, 3, 3));
}

/// Bags is TLC's standard module, taken from its TLA+ definitions.
#[test]
fn bags_are_a_standard_module() {
    let spec = r"---- MODULE BagSpec ----
EXTENDS Naturals, Bags
VARIABLE b
Init == b = EmptyBag
Next == BagCardinality(b) < 3 /\ \E e \in {1, 2} : b' = b (+) SetToBag({e})
Inv == /\ CopiesIn(1, b) + CopiesIn(2, b) = BagCardinality(b)
       /\ b (-) b = EmptyBag
       /\ IsABag(b) \/ b = EmptyBag
====";
    let report = run_modules(&[spec], "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE");
    assert!(matches!(report.outcome, Outcome::Ok), "{:?}", report.outcome);
    assert_eq!(counts(&report), (10, 13, 4));
}
