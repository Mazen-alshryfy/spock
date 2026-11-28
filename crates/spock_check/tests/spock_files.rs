//! Checking `.spock` files (RFD0003): models chosen by name, declared types checked as the first
//! invariants, and imports that keep TLC's answers.

use spock_check::{Options, Outcome, Report, check};
use spock_eval::{Model, import::import};

fn write(dir: &std::path::Path, name: &str, source: &str) -> std::path::PathBuf {
    let path = dir.join(name);
    std::fs::write(&path, source).expect("the file is written");
    path
}

fn run(model: &Model) -> Report {
    check(model, &Options { workers: 1, ..Options::default() })
}

const COUNTER: &str = r#"
module Counter
extends Naturals

const Max

var x: 0..Max                 // the type is checked on every state
var phase: "up" | "down"

init {
  x = 0
  phase = "up"
}

action Up {
  phase == "up"
  x < Max
  x' = x + 1
}

action Turn {
  x == Max
  phase' = "down"
}

next = any { Up, Turn }

invariant Small = x < 3

model Fits {
  Max = 3
}

model TooBig {
  Max = 3
  next Overflow
}

action Overflow = Up or x' = x + 1

model Checked {
  Max = 5
  check Small
}
"#;

#[test]
fn a_spock_file_is_checked_by_model() {
    let dir = tempfile::tempdir().unwrap();
    let spec = write(dir.path(), "Counter.spock", COUNTER);
    assert_eq!(Model::spock_models(&spec).unwrap(), ["Fits", "TooBig", "Checked"]);
    assert!(Model::load_spock(&spec, None).is_err(), "several models need a name");

    let fits = run(&Model::load_spock(&spec, Some("Fits")).unwrap());
    assert!(matches!(fits.outcome, Outcome::Ok), "{:?}", fits.outcome);
    assert_eq!(fits.distinct, 5);

    let checked = run(&Model::load_spock(&spec, Some("Checked")).unwrap());
    let Outcome::InvariantViolated { name, trace } = checked.outcome else { panic!("Small fails") };
    assert_eq!((name.as_str(), trace.len()), ("Small", 4));
}

#[test]
fn a_declared_type_is_the_first_invariant() {
    let dir = tempfile::tempdir().unwrap();
    let spec = write(dir.path(), "Counter.spock", COUNTER);
    let report = run(&Model::load_spock(&spec, Some("TooBig")).unwrap());
    let Outcome::InvariantViolated { name, trace } = report.outcome else {
        panic!("x leaves its type: {:?}", report.outcome)
    };
    assert_eq!(name, "x: 0..Max");
    assert_eq!(trace.len(), 5);
}

const TLA: &str = r"---- MODULE Pair ----
EXTENDS Naturals
CONSTANT N
VARIABLES a, b
TypeOK == /\ a \in 0..N
          /\ b \subseteq 0..N
Init == a = 0 /\ b = {}
Next == /\ a < N
        /\ a' = a + 1
        /\ b' = b \cup {a}
Used == TypeOK /\ a >= 0
====";

#[test]
fn an_import_turns_a_first_invariant_into_types_only_when_every_model_checks_it_first() {
    let dir = tempfile::tempdir().unwrap();
    let spec = write(dir.path(), "Pair.tla", TLA);
    let first =
        write(dir.path(), "First.cfg", "CONSTANT N = 3\nINIT Init\nNEXT Next\nINVARIANT TypeOK");
    let later = write(
        dir.path(),
        "Later.cfg",
        "CONSTANT N = 3\nINIT Init\nNEXT Next\nINVARIANT Used TypeOK",
    );

    let typed = spock_syntax::print_spock(&import(&spec, std::slice::from_ref(&first)).unwrap());
    assert!(typed.contains("var a: 0..N,\n    b: Set[0..N]"), "{typed}");
    assert!(!typed.contains("check"), "the model no longer checks TypeOK:\n{typed}");
    assert!(typed.contains("def TypeOK"), "Used still uses TypeOK:\n{typed}");

    let untyped = spock_syntax::print_spock(&import(&spec, &[first.clone(), later]).unwrap());
    assert!(untyped.contains("var a, b"), "{untyped}");
    assert!(untyped.contains("check Used, TypeOK"), "{untyped}");

    // Both check the same states.
    let path = write(dir.path(), "Pair.spock", &typed);
    let via_spock = run(&Model::load_spock(&path, None).unwrap());
    let direct = run(&Model::load_files(&spec, Some(&first)).unwrap());
    assert!(matches!(via_spock.outcome, Outcome::Deadlock { .. }));
    assert_eq!(
        (via_spock.distinct, via_spock.generated, via_spock.depth),
        (direct.distinct, direct.generated, direct.depth)
    );
}
