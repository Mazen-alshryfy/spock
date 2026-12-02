use std::process::Command;

use serde_json::Value;

fn spock() -> Command {
    Command::new(env!("CARGO_BIN_EXE_spock"))
}

fn has_z3() -> bool {
    Command::new("z3").arg("--version").output().is_ok_and(|o| o.status.success())
}

fn write_spec(dir: &tempfile::TempDir, name: &str, body: &str) -> String {
    let path = dir.path().join(name);
    std::fs::write(&path, body).unwrap();
    path.to_str().unwrap().to_owned()
}

#[test]
fn prove_succeeds_and_emits_json() {
    if !has_z3() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let spec = write_spec(
        &dir,
        "counter.spock",
        r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action inc(self) -> State { Self { ..self, x: self.x + 1 } }
    fn nonneg(self) -> Bool { self.x >= 0 }
}
model m {
    init = State::init;
    next = State::inc;
    invariants = [State::nonneg];
}
"#,
    );

    let out = spock().args(["prove", &spec]).output().unwrap();
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("m: proved "), "stdout: {stdout}");
    assert!(stdout.contains('🖖'), "stdout: {stdout}");

    let out = spock().args(["prove", &spec, "--json"]).output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["outcome"]["kind"], "proved");
    assert_eq!(v["failed"], 0);
    assert!(v["proved"].as_u64().unwrap() > 0);
}

#[test]
fn prove_reports_cti_and_quote_on_failure() {
    if !has_z3() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let spec = write_spec(
        &dir,
        "bad.spock",
        r#"
struct State { x: Int, y: Int }
impl State {
    action init() -> State { State { x: 0, y: 0 } }
    action step(self) -> State { Self { ..self, x: self.y } }
    fn x_nonneg(self) -> Bool { self.x >= 0 }
}
model m {
    init = State::init;
    next = State::step;
    invariants = [State::x_nonneg];
}
"#,
    );

    let out = spock().args(["prove", &spec]).output().unwrap();
    assert_eq!(out.status.code(), Some(12));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("counterexample to induction:"), "stdout: {stdout}");
    assert!(stdout.contains("— Spock"), "stdout: {stdout}");

    let out = spock().args(["prove", &spec, "--json"]).output().unwrap();
    assert_eq!(out.status.code(), Some(12));
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["outcome"]["kind"], "failed");
    assert!(!v["failures"].as_array().unwrap().is_empty());
    assert!(v["failures"][0]["pre"].is_object());
    assert!(v["failures"][0]["post"].is_object());
}

#[test]
fn check_symbolic_finds_bug_and_passes_safe_model() {
    if !has_z3() {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let bad = write_spec(
        &dir,
        "bad_sym.spock",
        r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action inc(self) -> State { Self { ..self, x: self.x + 1 } }
    fn below_three(self) -> Bool { self.x < 3 }
}
model m {
    init = State::init;
    next = State::inc;
    invariants = [State::below_three];
}
"#,
    );

    let out = spock().args(["check", &bad, "--symbolic", "--depth", "5"]).output().unwrap();
    assert_eq!(out.status.code(), Some(12));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("invariant State::below_three is violated"), "stdout: {stdout}");
    assert!(stdout.contains("4 states"), "stdout: {stdout}");
    assert!(stdout.contains("— Spock"), "stdout: {stdout}");

    let out =
        spock().args(["check", &bad, "--symbolic", "--depth", "5", "--json"]).output().unwrap();
    assert_eq!(out.status.code(), Some(12));
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["mode"], "symbolic");
    assert_eq!(v["outcome"]["kind"], "invariant");
    assert_eq!(v["trace"].as_array().unwrap().len(), 4);

    // Within depth 2, x reaches at most 2 < 3 so symbolic check passes.
    let out = spock().args(["check", &bad, "--symbolic", "--depth", "2"]).output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(stdout.contains("ok, symbolic up to depth 2"), "stdout: {stdout}");
    assert!(stdout.contains('🖖'), "stdout: {stdout}");
}
