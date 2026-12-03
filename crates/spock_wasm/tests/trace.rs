//! `trace`, natively: the report `spock trace --json` prints, by the same code.

use serde_json::Value;
use spock_wasm::{TraceOptions, options_of, trace_report};

/// RFD0008's counter.
const COUNTER: &str = r#"
type Proc;

struct State {
    x: Int,
    done: Set<Proc>,
}

impl State {
    action init() -> State {
        State { x: 0, done: {} }
    }

    action incr(self, p: Proc) -> State {
        require !(p in self.done);
        Self { ..self, x: self.x + 1, done: self.done | {p} }
    }

    action next(self) -> State {
        any p: Proc { self.incr(p) }
    }
}

model two {
    type Proc = {a, b};
    init = State::init;
    next = State::next;
    deadlock = false;
}
"#;

fn trace(text: &str, options: &str) -> Value {
    let options: TraceOptions = options_of(options).expect("the options");
    serde_json::from_str(&trace_report(COUNTER, text, &options)).expect("a report is JSON")
}

#[test]
fn a_run_the_spec_allows_matches_and_says_what_it_covers() {
    let run = r#"{"state":{"x":0,"done":[]}}
{"action":"incr","args":["a"],"state":{"x":1}}
{"action":"incr","args":["b"],"state":{"x":2}}
"#;
    let report = trace(run, r#"{"tracePath": "run.jsonl"}"#);
    assert_eq!(report["outcome"]["kind"], "matches");
    assert_eq!(report["trace"], "run.jsonl");
    assert_eq!((report["states"].as_u64(), report["matched"].as_u64()), (Some(3), Some(3)));
    assert_eq!(report["coverage"]["actions"], serde_json::json!(["State::incr"]));
}

#[test]
fn a_lost_update_diverges_at_its_line() {
    let lost = r#"{"state":{"x":0,"done":[]}}
{"action":"incr","args":["a"],"state":{"x":1}}
{"action":"incr","args":["b"],"state":{"x":1}}
"#;
    let report = trace(lost, "{}");
    assert_eq!(report["outcome"]["kind"], "diverges");
    assert_eq!(report["outcome"]["line"], 3);
    assert_eq!(report["matched"], 2);
}

#[test]
fn a_trace_that_isnt_json_is_located_in_the_trace() {
    let report = trace("{\"state\":{\"x\":0,\"done\":[]}}\nnot json\n", "{}");
    assert_eq!(report["outcome"]["kind"], "error");
    assert_eq!(report["outcome"]["location"]["file"], "trace.jsonl");
    assert_eq!(report["outcome"]["location"]["line"], 2);
}
