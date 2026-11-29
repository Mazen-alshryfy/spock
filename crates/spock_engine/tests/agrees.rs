//! The compiled engine agrees with the interpreter, which is the oracle (RFD0004), on what
//! TLC parity asks of spock: the verdict, the distinct states, the depth and the length of
//! the behavior reported. Each spec exercises a part of the compiler.

use spock_check::{Options, Outcome, Report};
use spock_eval::Model;

/// Loads `module` with `config` from a fresh directory.
fn load(module: &str, config: &str) -> Model {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let name = module.split_whitespace().nth(2).expect("---- MODULE Name ----");
    let spec = dir.path().join(format!("{name}.tla"));
    let cfg = dir.path().join(format!("{name}.cfg"));
    std::fs::write(&spec, module).expect("the spec is written");
    std::fs::write(&cfg, config).expect("the config is written");
    Model::load_files(&spec, Some(&cfg)).unwrap_or_else(|err| panic!("{err}"))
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

/// Checks the model with both engines, with 1 and 4 workers, and returns what they agree on.
fn agree(module: &str, config: &str) -> (String, u64, u32, usize) {
    let model = load(module, config);
    let expected = parity(&spock_check::check(&model, &Options::default()));
    for workers in [1, 4] {
        let options = Options { workers, ..Options::default() };
        let compiled = spock_engine::check(&model, &options)
            .unwrap_or_else(|why| panic!("the compiled engine doesn't support {why}"));
        assert_eq!(parity(&compiled), expected, "with {workers} workers");
    }
    expected
}

#[test]
fn a_counterexample_is_a_shortest_behavior() {
    let die_hard = r"---- MODULE DieHard ----
EXTENDS Naturals
VARIABLES big, small
Init == big = 0 /\ small = 0
FillSmall == small' = 3 /\ big' = big
FillBig == big' = 5 /\ small' = small
EmptySmall == small' = 0 /\ big' = big
EmptyBig == big' = 0 /\ small' = small
SmallToBig == IF big + small =< 5 THEN big' = big + small /\ small' = 0
                                  ELSE big' = 5 /\ small' = small - (5 - big)
BigToSmall == IF big + small =< 3 THEN big' = 0 /\ small' = big + small
                                  ELSE big' = big - (3 - small) /\ small' = 3
Next == FillSmall \/ FillBig \/ EmptySmall \/ EmptyBig \/ SmallToBig \/ BigToSmall
NotSolved == big /= 4
====";
    let (verdict, _, _, length) = agree(die_hard, "INIT Init\nNEXT Next\nINVARIANT NotSolved");
    assert_eq!((verdict.as_str(), length), ("invariant NotSolved", 7));
}

const QUEUE: &str = r"---- MODULE Queue ----
EXTENDS Naturals, Sequences
CONSTANTS Msgs, Max
VARIABLES q, sent, got, seen
Init == q = <<>> /\ sent = 0 /\ got = [m \in Msgs |-> 0] /\ seen = {}
Send(m) == Len(q) < Max /\ q' = Append(q, [msg |-> m, n |-> sent]) /\ sent' = sent + 1
Recv == q /= <<>> /\ q' = Tail(q) /\ got' = [got EXCEPT ![Head(q).msg] = @ + 1]
                  /\ seen' = seen \cup {Head(q).n}
Next == (\E m \in Msgs : Send(m)) \/ Recv
Bounded == sent <= 4
Counted == sent = Len(q) + got[CHOOSE m \in Msgs : TRUE] + got[CHOOSE m \in Msgs : FALSE \/ TRUE]
TypeOK == /\ q \in Seq([msg : Msgs, n : 0..10])
          /\ got \in [Msgs -> 0..5]
          /\ seen \in SUBSET (0..10)
          /\ [i \in 1..2 |-> sent] \in [1..2 -> 0..5]
GotOnce == got \in [Msgs -> 0..1]
WrongDomain == [i \in 1..2 |-> sent] \in [1..3 -> 0..5]
====";

#[test]
fn a_variable_a_step_doesnt_name_keeps_its_value() {
    let queue = QUEUE;
    let config = "CONSTANTS Msgs = {a, b}\nMax = 2\nINIT Init\nNEXT Next\nCONSTRAINT Bounded";
    assert_eq!(agree(queue, config).0, "ok");
    let sum = "INVARIANT Counted";
    assert_eq!(agree(queue, &format!("{config}\n{sum}")).0, "invariant Counted");
}

#[test]
fn membership_in_constant_sets_is_decided_alike() {
    let config = "CONSTANTS Msgs = {a, b}\nMax = 2\nINIT Init\nNEXT Next\nCONSTRAINT Bounded";
    let queue = QUEUE;
    assert_eq!(agree(queue, &format!("{config}\nINVARIANT TypeOK")).0, "ok");
    assert_eq!(agree(queue, &format!("{config}\nINVARIANT GotOnce")).0, "invariant GotOnce");
    let wrong = agree(queue, &format!("{config}\nINVARIANT WrongDomain"));
    assert_eq!((wrong.0.as_str(), wrong.3), ("invariant WrongDomain", 1));
}

#[test]
fn a_recursive_operator_is_left_to_the_interpreter() {
    let life = r"---- MODULE Life ----
EXTENDS Integers
VARIABLE grid
RECURSIVE Sum(_, _)
Sum(f, S) == IF S = {} THEN 0 ELSE LET x == CHOOSE x \in S : TRUE IN f[x] + Sum(f, S \ {x})
Pos == {<<x, y>> : x, y \in 1..3}
sc[<<x, y>> \in (0..4) \X (0..4)] == IF x \in 1..3 /\ y \in 1..3 /\ grid[<<x, y>>] THEN 1 ELSE 0
score(p) == LET nbrs == {d \in {-1, 0, 1} \X {-1, 0, 1} : d /= <<0, 0>>}
                points == {<<p[1] + d[1], p[2] + d[2]>> : d \in nbrs}
            IN Sum(sc, points)
Init == grid \in [Pos -> BOOLEAN]
Next == grid' = [p \in Pos |-> (grid[p] /\ score(p) \in {2, 3}) \/ (~grid[p] /\ score(p) = 3)]
====";
    assert_eq!(agree(life, "INIT Init\nNEXT Next"), ("ok".to_string(), 512, 1, 0));
}

#[test]
fn forall_over_a_body_that_assigns_is_a_conjunction() {
    let forall = r"---- MODULE Forall ----
EXTENDS Naturals
VARIABLES x, y, n
Init == x = 0 /\ y = 0 /\ n \in 0..3
Step(i) == \/ x' = (x + i) % 4
           \/ y' = (y + i) % 3 /\ x' = x
Next == \/ \A i \in 1..n : Step(i)
        \/ \A i \in {k \in {2, 3, 5} : k <= n + 2} : Step(i)
====";
    let (verdict, distinct, _, _) = agree(forall, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE");
    assert_eq!(verdict, "ok");
    assert!(distinct > 4, "the walk branches: {distinct}");
}

#[test]
fn a_state_without_successors_is_a_deadlock() {
    let stuck = r"---- MODULE Stuck ----
EXTENDS Naturals
VARIABLE x
Init == x \in 0..2
Next == x < 5 /\ x' = x + 1
====";
    assert_eq!(agree(stuck, "INIT Init\nNEXT Next"), ("deadlock".to_string(), 6, 5, 4));
}

#[test]
fn choose_and_subset_pick_the_same_elements() {
    let pick = r#"---- MODULE Pick ----
EXTENDS Naturals, FiniteSets
VARIABLES s, last
Init == s = {} /\ last = "none"
Next == \E t \in SUBSET {"a", "b", "c"} :
          /\ Cardinality(t) = Cardinality(s) + 1
          /\ s \subseteq t
          /\ s' = t
          /\ last' = CHOOSE e \in t \ s : TRUE
NoC == last /= "c"
===="#;
    assert_eq!(agree(pick, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE").0, "ok");
    assert_eq!(agree(pick, "INIT Init\nNEXT Next\nINVARIANT NoC").0, "invariant NoC");
}
