//! The `.spock` syntax (RFD0003): what it parses to, and that printing gives it back.

use spock_syntax::{
    CfgValue, ConstantRhs,
    ast::{DefinitionKind, Expr, ExprKind, Module, Unit},
    parse_spock, print_spock,
    spans::without_spans,
    spock::{parse_spock_expr, print_spock_expr},
};

/// A compact rendering of an expression's structure.
fn show(expr: &Expr) -> String {
    let list = |items: &[Expr]| items.iter().map(show).collect::<Vec<_>>().join(" ");
    match &expr.kind {
        ExprKind::Bool(b) => b.to_string(),
        ExprKind::Number(n) => n.to_string(),
        ExprKind::String(s) => format!("{s:?}"),
        ExprKind::Name(n, args) if args.is_empty() => n.text.clone(),
        ExprKind::Name(n, args) => format!("{}({})", n.text, list(args)),
        ExprKind::Op(op, args) => format!("({op} {})", list(args)),
        ExprKind::And(items) => format!("(and {})", list(items)),
        ExprKind::Or(items) => format!("(or {})", list(items)),
        ExprKind::Prime(e) => format!("{}'", show(e)),
        ExprKind::FnApply(f, args) => format!("{}[{}]", show(f), list(args)),
        ExprKind::FnSet(a, b) => format!("[{} -> {}]", show(a), show(b)),
        ExprKind::Field(e, f) => format!("{}.{}", show(e), f.text),
        ExprKind::SetEnum(items) => format!("{{{}}}", list(items)),
        ExprKind::Tuple(items) => format!("<<{}>>", list(items)),
        ExprKind::Exists(bounds, body) => format!("(E{} {})", bounds.len(), show(body)),
        ExprKind::Forall(bounds, body) => format!("(A{} {})", bounds.len(), show(body)),
        ExprKind::Except(f, updates) => format!("(except {} {})", show(f), updates.len()),
        ExprKind::Record(fields) => format!(
            "[{}]",
            fields
                .iter()
                .map(|(n, e)| format!("{} |-> {}", n.text, show(e)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        ExprKind::RecordSet(fields) => format!(
            "[{}]",
            fields
                .iter()
                .map(|(n, e)| format!("{}: {}", n.text, show(e)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        ExprKind::FnCons(bounds, body) => format!("(fn{} {})", bounds.len(), show(body)),
        ExprKind::BoxAction(a, v) => format!("[{}]_{}", show(a), show(v)),
        ExprKind::Unchanged(e) => format!("(unchanged {})", show(e)),
        other => format!("{other:?}").chars().take(24).collect(),
    }
}

fn parse(source: &str) -> String {
    show(&parse_spock_expr(source).unwrap())
}

/// Parses `source`, prints the tree and parses that: the trees are the same, spans aside.
fn round_trip(source: &str) -> Vec<Module> {
    let modules = parse_spock(source).unwrap();
    let printed = print_spock(&modules);
    let back = parse_spock(&printed).unwrap_or_else(|e| panic!("{e:?} in\n{printed}"));
    assert_eq!(without_spans(&modules), without_spans(&back), "printed:\n{printed}");
    modules
}

const TWO_PHASE: &str = r#"
module TwoPhase

const RM: Set[Atom]

type RMState = "working" | "prepared" | "committed" | "aborted"
type Message = { type: "Prepared", rm: RM } | { type: "Commit" | "Abort" }

var rmState: RM -> RMState          // types are sets, so this line is TypeOK
var tmState: "init" | "committed" | "aborted"
var tmPrepared: Set[RM]
var msgs: Set[Message]

init {
  rmState = { rm -> "working" for rm in RM }
  tmState = "init"
  tmPrepared = {}
  msgs = {}
}

action RMPrepare(rm: RM) {          // each line is a conjunct: a guard or x' = e
  rmState[rm] == "working"
  rmState' = rmState with [rm] = "prepared"
  msgs' = msgs | {{ type: "Prepared", rm }}
}

action Phase1b(acc: Acceptor) {
  any m in msgs {
    m.type == "phase1a"
    aState[m.ins][acc].mbal < m.bal
    aState' = aState with [m.ins][acc].mbal = m.bal
  }
}

next = any {
  TMCommit, TMAbort,
  any rm in RM: any { TMRcvPrepared(rm), RMPrepare(rm), RMChooseToAbort(rm) },
}

invariant Consistent =
  all r1, r2 in RM: not (rmState[r1] == "aborted" and rmState[r2] == "committed")

model ThreeRMs {                    // replaces the .cfg
  RM = {:r1, :r2, :r3}
  check Consistent
}
"#;

#[test]
fn the_sketch_parses_to_tla_trees() {
    let modules = round_trip(TWO_PHASE);
    let [module] = &modules[..] else { panic!("one module") };
    assert_eq!(module.name.text, "TwoPhase");
    let definitions: Vec<(&str, String)> = module
        .units
        .iter()
        .filter_map(|unit| match unit {
            Unit::Definition(def) => match &def.kind {
                DefinitionKind::Operator { body, .. } => Some((def.name.text.as_str(), show(body))),
                _ => None,
            },
            _ => None,
        })
        .collect();
    let find = |name: &str| definitions.iter().find(|(n, _)| *n == name).unwrap().1.clone();
    assert_eq!(
        find("RMState"),
        r#"(\cup (\cup (\cup {"working"} {"prepared"}) {"committed"}) {"aborted"})"#
    );
    assert_eq!(
        find("Message"),
        r#"(\cup [type: {"Prepared"}, rm: RM] [type: (\cup {"Commit"} {"Abort"})])"#
    );
    assert_eq!(
        find("Init"),
        r#"(and (= rmState (fn1 "working")) (= tmState "init") (= tmPrepared {}) (= msgs {}))"#
    );
    assert_eq!(
        find("RMPrepare"),
        r#"(and (= rmState[rm] "working") (= rmState' (except rmState 1)) (= msgs' (\cup msgs {[type |-> "Prepared", rm |-> rm]})))"#
    );
    assert_eq!(
        find("Phase1b"),
        r#"(and (E1 (and (= m.type "phase1a") (< aState[m.ins][acc].mbal m.bal) (= aState' (except aState 1)))))"#
    );
    assert_eq!(
        find("Next"),
        "(or TMCommit TMAbort (E1 (or TMRcvPrepared(rm) RMPrepare(rm) RMChooseToAbort(rm))))"
    );
    assert_eq!(
        find("Consistent"),
        r#"(A2 (~ (and (= rmState[r1] "aborted") (= rmState[r2] "committed"))))"#
    );
    let vars: Vec<String> = module
        .units
        .iter()
        .filter_map(|unit| match unit {
            Unit::Variables(decls) => Some(show(decls[0].ty.as_ref().unwrap())),
            _ => None,
        })
        .collect();
    assert_eq!(vars[0], "[RM -> RMState]");
    assert_eq!(vars[2], "(SUBSET RM)");
    let Some(Unit::Model(model)) = module.units.last() else { panic!("a model") };
    let config = &model.config;
    assert_eq!(config.init.as_ref().unwrap().text, "Init");
    assert_eq!(config.next.as_ref().unwrap().text, "Next");
    assert_eq!(config.invariants[0].text, "Consistent");
    let ConstantRhs::Value { value: CfgValue::Set(values), .. } = &config.constants[0].rhs else {
        panic!("RM is a set")
    };
    assert_eq!(values[0], CfgValue::ModelValue("r1".into()));
}

#[test]
fn precedence() {
    assert_eq!(parse("a or b and c"), "(or a (and b c))");
    assert_eq!(parse("not a == b"), "(~ (= a b))");
    assert_eq!(parse("x in S -> T"), "(\\in x [S -> T])");
    assert_eq!(parse("a + b * c - d"), "(- (+ a (* b c)) d)");
    assert_eq!(parse("a - (b + c) % 2"), "(- a (% (+ b c) 2))");
    assert_eq!(parse("S | T & U"), "(\\cap (\\cup S T) U)");
    assert_eq!(parse("x not in S \\ T"), "(\\notin x (\\ S T))");
    assert_eq!(parse("a => b => c"), "(=> a (=> b c))");
    assert_eq!(parse("f with [a] = 1 + 2"), "(except f 1)");
    assert_eq!(parse("-x' + 1"), "(+ (-. x') 1)");
    assert_eq!(parse("a `\\prec` b"), "(\\prec a b)");
    assert_eq!(parse("[Next]_[x, y]"), "[Next]_<<x y>>");
}

#[test]
fn newlines_end_items_unless_an_operator_continues_them() {
    assert_eq!(parse("all {\n  a\n  and b\n  c\n}"), "(and (and a b) c)");
    assert_eq!(parse("all { a, b,\n c, }"), "(and a b c)");
    // `[` and `(` on a new line start an item: they don't apply the line before.
    assert_eq!(parse("all {\n  f\n  [a, b] == x\n}"), "(and f (= <<a b>> x))");
    // In parentheses, newlines are spaces.
    assert_eq!(parse("all {\n  (a\n  + b) == c\n}"), "(and (= (+ a b) c))");
}

#[test]
fn sets_records_and_functions() {
    assert_eq!(parse("{a: 1, b}"), "[a |-> 1, b |-> b]");
    assert_eq!(parse("[a: S, b: T]"), "[a: S, b: T]");
    assert_eq!(parse("{x -> x + 1 for x in S}"), "(fn1 (+ x 1))");
    assert_eq!(parse("{x, y -> x for x, y in S}"), "(fn2 x)");
    assert!(matches!(parse_spock_expr("{x in S if x > 1}").unwrap().kind, ExprKind::SetFilter(..)));
    assert!(matches!(parse_spock_expr("{x + 1 for x in S}").unwrap().kind, ExprKind::SetMap(..)));
    assert!(parse_spock_expr("{y -> 1 for x in S}").is_err());
}

#[test]
fn models_are_configs() {
    let modules = round_trip(
        "module M\nmodel A {\n  N = MCN in Voting\n  I!J!K = 2\n  F(1, \"a\") = true\n  no behavior\n  allow deadlock\n  check `deadlock`\n}\n\
         model B {\n  spec Spec\n  property P, Q\n  symmetry S\n  view V\n  constraint C\n  action_constraint D\n}\n",
    );
    let configs: Vec<_> = modules[0]
        .units
        .iter()
        .filter_map(|unit| match unit {
            Unit::Model(model) => Some(&model.config),
            _ => None,
        })
        .collect();
    let [a, b] = &configs[..] else { panic!("two models") };
    assert!(a.init.is_none() && a.next.is_none() && a.specification.is_none());
    assert_eq!(a.check_deadlock, Some(false));
    assert_eq!(a.invariants[0].text, "deadlock");
    assert!(matches!(&a.constants[0].rhs, ConstantRhs::Substitution(n) if n.text == "MCN"));
    assert_eq!(a.constants[0].module.as_ref().unwrap().text, "Voting");
    assert_eq!(a.constants[1].instances.len(), 2);
    assert!(b.init.is_none() && b.specification.is_some());
    assert_eq!(b.properties.len(), 2);
}

#[test]
fn modules_instances_and_odd_tla() {
    round_trip(
        "module Outer\nextends Naturals\n\
         local instance Inner(N = 3)\n\
         instance I(p) = Inner(N = p, `+` = Plus)\n\
         recursive F(_)\n\
         def F(n) = if n == 0 then 0 else F(n - 1)\n\
         def `\\prec`(a, b) = a < b\n\
         def G(Op(_, _)) = Op(1, 2) + I(1)!Val + Init!1\n\
         def H = let { recursive R(_)\n R(x) = x\n instance J = Inner } in R(1)\n\
         def L = lab:: lambda x: x\n\
         def Live = always eventually P and WF_vars(A) and SF_[x, y](B) and <<A>>_v and all var z: z\n\
         assume A = N > 0\n\
         theorem T = true\n\
         theorem\n\
         module Inner {\n  extends Naturals\n  const N\n  def Val = N\n}\n\
         model M {\n  init Start\n  next Step\n}\n\
         module Other\nconst X\n",
    );
}

#[test]
fn the_printer_parenthesizes_what_needs_it() {
    for source in [
        "(a or b) and c",
        "not (a and b)",
        "(all x in S: P) and Q",
        "(f with [a] = 1)[b]",
        "(if c then a else b) + 1",
        "{(S -> T)}",
        "case { a => 1, (b => c) => 2, other => 3 }",
        "a - (b - c)",
        "(a == b) == c",
        "-(-x)",
        "(x')'",
    ] {
        let expr = parse_spock_expr(source).unwrap();
        let printed = print_spock_expr(&expr);
        let back = parse_spock_expr(&printed).unwrap_or_else(|e| panic!("{printed}: {e:?}"));
        assert_eq!(without_spans(&expr), without_spans(&back), "{source} printed as {printed}");
    }
}
