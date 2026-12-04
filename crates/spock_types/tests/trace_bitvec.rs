use spock_ir::{Seen, Value};
use spock_types::{load, trace};

const SOURCE: &str = r#"
    struct State { high: u64, low: i64, counts: Map<i8, u64> }
    impl State {
        action init() -> State {
            State { high: 18446744073709551615u64, low: -9223372036854775808i64, counts: {-1i8 -> 1u64} }
        }
        action set(self, n: u64) -> State { Self { ..self, high: n } }
        action next(self) -> State { self.set(self.high) }
    }
    model m { init = State::init; next = State::next; }
"#;

fn bits(s: &str) -> Value {
    Value::BitVec(s.parse().unwrap())
}

#[test]
fn text_and_json_preserve_exact_scalars_and_typed_map_keys() {
    let program = load("bits.spock", SOURCE, None).unwrap();
    let text = "1 State::init\n\
                \x20 high = 18446744073709551615u64\n\
                \x20 low = -9223372036854775808i64\n\
                \x20 counts = {-1i8 -> 1u64}\n\
                2 State::set(18446744073709551615u64)\n\
                \x20 counts[-1i8] = 18446744073709551615u64\n";
    let json = r#"
{"action":"State::init","state":{"high":{"type":"u64","value":"18446744073709551615"},"low":{"type":"i64","value":"-9223372036854775808"},"counts":[[{"type":"i8","value":"-1"},{"type":"u64","value":"1"}]]}}
{"action":"State::set","args":[{"type":"u64","value":"18446744073709551615"}],"state":{"counts[-1i8]":{"type":"u64","value":"18446744073709551615"}}}
"#;
    let read_text = trace(&program, "text.trace", text).unwrap();
    let read_json = trace(&program, "wire.jsonl", json.trim()).unwrap();
    for (text, json) in read_text.events.iter().zip(&read_json.events) {
        assert_eq!(text.action, json.action);
        assert_eq!(text.state, json.state);
    }
    assert_eq!(read_text.events.len(), 2);
    assert_eq!(read_json.events.len(), 2);
    assert_eq!(
        read_text.events[0].state,
        Seen::Fields(vec![
            Seen::Is(bits("18446744073709551615u64")),
            Seen::Is(bits("-9223372036854775808i64")),
            Seen::Is(Value::Map(vec![(bits("-1i8"), bits("1u64"))])),
        ])
    );
}

#[test]
fn shorthand_map_keys_and_change_paths_use_typed_spock_literals() {
    let program = load("bits.spock", SOURCE, None).unwrap();
    let shorthand = r#"{"state":{"counts":{"-1i8":{"type":"u64","value":"1"}}}}"#;
    let read = trace(&program, "keys.jsonl", shorthand).unwrap();
    assert_eq!(
        read.events[0].state,
        Seen::Fields(vec![
            Seen::Unknown,
            Seen::Unknown,
            Seen::Is(Value::Map(vec![(bits("-1i8"), bits("1u64"))]))
        ])
    );
    for wrong in ["-1", "-1i16", "-129i8"] {
        let map = format!(r#"{{"state":{{"counts":{{"{wrong}":{{"type":"u64","value":"1"}}}}}}}}"#);
        let path = format!(r#"{{"state":{{"counts[{wrong}]":{{"type":"u64","value":"1"}}}}}}"#);
        assert!(trace(&program, "keys.jsonl", &map).is_err(), "accepted {map}");
        assert!(trace(&program, "keys.jsonl", &path).is_err(), "accepted {path}");
    }
}

#[test]
fn malformed_wire_values_are_rejected_at_the_nested_map_position() {
    let program = load("bits.spock", SOURCE, None).unwrap();
    for invalid in [
        r#"{"type":"u32","value":"1"}"#,
        r#"{"type":"i64","value":"1"}"#,
        r#"{"type":"u64","value":18446744073709551615}"#,
        r#"{"type":"u64","value":"18446744073709551616"}"#,
        r#"{"type":"u64","value":"01"}"#,
        r#"{"type":"u64","value":"1_0"}"#,
        r#"{"type":"u64","value":"+1"}"#,
        r#"{"type":"u64","value":"1e3"}"#,
        r#"{"type":"u64","value":"1","extra":false}"#,
        r#"["u64","1"]"#,
        r#""18446744073709551615u64""#,
        "18446744073709551615",
    ] {
        let json =
            format!(r#"{{"state":{{"counts":[[{{"type":"i8","value":"-1"}},{invalid}]]}}}}"#);
        let err = trace(&program, "bad.jsonl", &json).expect_err(invalid);
        assert!(err[0].message.contains("state.counts[0][1]"), "{invalid}: {}", err[0].message);
    }
    let wrong_key =
        r#"{"state":{"counts":[[{"type":"i8","value":"-0"},{"type":"u64","value":"1"}]]}}"#;
    let err = trace(&program, "bad.jsonl", wrong_key).unwrap_err();
    assert!(err[0].message.contains("state.counts[0][0]"));
}

#[test]
fn observations_require_the_exact_text_suffix_and_known_arguments_remain_typed() {
    let program = load("bits.spock", SOURCE, None).unwrap();
    for wrong in ["1", "1u32", "1i64", "18446744073709551616u64"] {
        let text = format!("1 State::init\n  high = {wrong}\n");
        assert!(trace(&program, "bad.trace", &text).is_err(), "accepted {wrong}");
    }
    let bad = "{\"action\":\"State::init\"}\n{\"action\":\"State::set\",\"args\":[{\"type\":\"u32\",\"value\":\"1\"}]}";
    let err = trace(&program, "bad.jsonl", bad).unwrap_err();
    assert!(err[0].message.contains("args[0]: expected u64, found u32"));
}
