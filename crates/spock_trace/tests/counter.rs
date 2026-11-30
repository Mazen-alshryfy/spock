//! RFD0008's guide, end to end: code that increments a counter records its steps, and the
//! trace is checked against the spec.

use std::{
    sync::{
        Mutex,
        atomic::{AtomicI64, Ordering::SeqCst},
    },
    thread,
};

use serde_json::json;
use spock_trace::{Trace, check};

const SPEC: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/counter.spock");

#[test]
fn a_counter_behind_a_lock_follows_the_spec() {
    for _ in 0..20 {
        let trace = Trace::new();
        trace.init(json!({ "x": 0, "done": [] }));
        let x = Mutex::new(0);
        thread::scope(|s| {
            for p in ["a", "b"] {
                let (x, trace) = (&x, &trace);
                s.spawn(move || {
                    let mut x = x.lock().unwrap();
                    *x += 1;
                    // Recorded while the lock is held, so no other step comes between.
                    trace.step("incr", p, json!({ "x": *x }));
                });
            }
        });
        let matched = check(SPEC, Some("two"), &trace).unwrap();
        assert_eq!((matched.lines, matched.most), (3, 1));
    }
}

#[test]
fn a_lost_update_fails_at_its_line() {
    // Both read 0 before either writes, as an unlucky schedule of a read and a write would.
    let trace = Trace::new();
    trace.init(json!({ "x": 0, "done": [] }));
    let x = AtomicI64::new(0);
    let (a, b) = (x.load(SeqCst), x.load(SeqCst));
    x.store(a + 1, SeqCst);
    trace.step("incr", ["a"], json!({ "x": a + 1 }));
    x.store(b + 1, SeqCst);
    trace.step("incr", ["b"], json!({ "x": b + 1 }));
    let rejected = check(SPEC, Some("two"), &trace).unwrap_err();
    assert_eq!(rejected.line, Some(3));
    // What `spock trace` prints for the same trace, but for how long it took.
    let printed = rejected.to_string();
    let (report, took) = printed.rsplit_once(" generated in ").expect("a summary");
    assert_eq!(
        report,
        r#"error: no behavior of two matches line 3 of the trace
 --> the trace:3:1
  |
3 | {"action":"incr","args":["b"],"state":{"x":1}}
  | ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
the spec's State::incr(b) gives x = 2, and the line says x = 1
a behavior that matches lines 1 to 2, 2 states:
  1  State::init  // line 1
       x = 0
       done = {}
  2  State::incr(a)  // line 2
       x = 1
       done = {a}
two: a behavior matches 2 of 3 states of the trace (at most 1 candidate state, 4"#
    );
    assert!(took.ends_with(" s)\n"), "{took}");
}

#[test]
fn a_trace_names_its_errors() {
    let trace = Trace::new();
    trace.init(json!({ "x": 0 }));
    trace.step("decr", ["a"], json!({}));
    let rejected = check(SPEC, Some("two"), &trace).unwrap_err();
    assert!(rejected.to_string().contains("decr"), "{rejected}");
    assert_eq!(rejected.line, Some(2));
    let missing = check("no/such.spock", None, &trace).unwrap_err();
    assert!(missing.to_string().starts_with("can't read no/such.spock"), "{missing}");
}

#[test]
fn a_trace_written_to_a_file_reads_back() {
    let path = std::env::temp_dir().join(format!("spock-trace-{}.jsonl", std::process::id()));
    let trace = Trace::to_file(&path).unwrap();
    trace.init(json!({ "x": 0, "done": [] }));
    trace.step("incr", "a", json!({ "x": 1, "done": ["a"] }));
    trace.saw(json!({ "x": 1 }));
    let written = std::fs::read_to_string(&path).unwrap();
    std::fs::remove_file(&path).unwrap();
    assert_eq!(written, trace.text());
    assert_eq!(trace.lines().len(), 3);
    assert_eq!(check(SPEC, Some("two"), &trace).unwrap().lines, 3);
}
