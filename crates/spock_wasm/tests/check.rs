//! `check`, natively: the report `spock check --json` prints, by the same code.

use serde_json::Value;
use spock_wasm::{CheckOptions, check_report, options_of};

fn spec(file: &str) -> String {
    let path = format!("{}/../../specs/{file}", env!("CARGO_MANIFEST_DIR"));
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"))
}

fn check(source: &str, options: &str) -> Value {
    let options: CheckOptions = options_of(options).expect("the options");
    serde_json::from_str(&check_report(source, &options)).expect("a report is JSON")
}

#[test]
fn a_violation_is_reported_with_its_trace() {
    let report = check(&spec("die_hard.spock"), r#"{"path": "specs/die_hard.spock"}"#);
    assert_eq!(report["spec"], "specs/die_hard.spock");
    assert_eq!(report["outcome"]["kind"], "invariant");
    assert_eq!(report["outcome"]["name"], "State::not_solved");
    assert_eq!(report["trace"].as_array().map(Vec::len), Some(7));
}

#[test]
fn a_model_that_holds_has_tlcs_counts() {
    let report = check(&spec("tcommit.spock"), r#"{"model": "three_rms"}"#);
    assert_eq!(report["outcome"]["kind"], "ok");
    assert_eq!((report["distinct"].as_u64(), report["depth"].as_u64()), (Some(34), Some(7)));
    assert_eq!(report["spec"], "spec.spock");
}

#[test]
fn a_spec_error_is_located_in_the_spec() {
    let report = check("type Pid = 0..=1;\nmodel m { init = nope; }\n", "{}");
    assert_eq!(report["outcome"]["kind"], "error");
    assert_eq!(report["outcome"]["location"]["file"], "spec.spock");
    assert_eq!(report["outcome"]["location"]["line"], 2);
}

#[test]
fn the_cap_on_distinct_states_stops_the_check() {
    let report = check(&spec("tcommit.spock"), r#"{"model": "three_rms", "maxDistinct": 5}"#);
    assert_eq!(report["outcome"]["kind"], "error");
    let message = report["outcome"]["message"].as_str().expect("a message");
    assert!(message.starts_with("stopped after"), "{message}");
}

#[test]
fn unknown_options_are_refused() {
    let err = options_of::<CheckOptions>(r#"{"modle": "m"}"#).expect_err("a typo");
    assert!(err.contains("unknown field `modle`"), "{err}");
}
