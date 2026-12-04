//! How long a trace session takes to push an event (RFD0008, RFD0011): a system that checks
//! its own steps pushes one for each step it takes, and waits for the answer.
//!
//! The model is a counter whose events see the action and the state. In `counter`, a state
//! has no invariant, so a push costs what the session itself does; in `invariant`, each state
//! is checked against an invariant of 1,000 terms, as a spec with real properties would be.
//! A run opens a session, pushes `WARMUP` events unmeasured, then `EVENTS` more, each timed
//! on its own with the monotonic clock, and prints one JSON object: the pushes per second, the
//! latency's p50, p95, p99 and max in microseconds, and two correctness counters, the pushes
//! that answered one state as they should, and the events the session matched.
//!
//! usage: session_push counter|invariant [EVENTS] [WARMUP]

use std::time::Instant;

use spock_engine::trace::{Options, Session};
use spock_ir::{ActionId, Event, Seen, Value};

/// The counter, with `terms` terms in its invariant: all false but the last, so a check reads
/// every one.
fn spec(terms: usize) -> String {
    let invariant = match terms {
        0 => String::new(),
        n => {
            let mut terms: Vec<String> = (1..n).map(|i| format!("self.x == -{i}")).collect();
            terms.push("self.x >= 0".into());
            format!("    fn inv(self) -> Bool {{ {} }}\n", terms.join(" || "))
        }
    };
    let invariants = if terms == 0 { "" } else { " invariants = [State::inv];" };
    format!(
        "struct State {{ x: Int }}
impl State {{
    action init() -> State {{ State {{ x: 0 }} }}
    action tick(self) -> State {{ Self {{ x: self.x + 1 }} }}
    action next(self) -> State {{ self.tick() }}
{invariant}}}
model m {{ init = State::init; next = State::next; deadlock = false;{invariants} }}
"
    )
}

/// The `i`th event of the counter's trace: its initial state, or a tick to `i`.
fn event(tick: ActionId, i: u32) -> Event {
    Event {
        action: (i > 0).then(|| (tick, Vec::new())),
        state: Seen::Fields(vec![Seen::Is(Value::Int(i64::from(i)))]),
        line: i + 1,
    }
}

/// The `q`th quantile of `sorted`.
fn quantile(sorted: &[f64], q: f64) -> f64 {
    sorted[((sorted.len() - 1) as f64 * q).round() as usize]
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let workload = args.first().map_or("counter", String::as_str);
    let events: u32 = args.get(1).map_or(100_000, |a| a.parse().expect("EVENTS"));
    let warmup: u32 = args.get(2).map_or(1_000, |a| a.parse().expect("WARMUP"));
    let terms = match workload {
        "counter" => 0,
        "invariant" => 1_000,
        other => panic!("no workload {other}: counter or invariant"),
    };
    let program = spock_types::load("counter.spock", &spec(terms), Some("m")).expect("the spec");
    let found = program.actions.iter().position(|a| a.name == "State::tick");
    let tick = ActionId(found.expect("State::tick") as u32);
    let mut session = Session::open(&program, &Options::default()).expect("a session");
    let mut answered = 0u32;
    for i in 0..warmup {
        answered += u32::from(session.push(&event(tick, i)) == Ok(1));
    }
    let mut micros = Vec::with_capacity(events as usize);
    let started = Instant::now();
    for i in warmup..warmup + events {
        let event = event(tick, i);
        let pushed = Instant::now();
        let answer = session.push(&event);
        micros.push(pushed.elapsed().as_secs_f64() * 1e6);
        answered += u32::from(answer == Ok(1));
    }
    let seconds = started.elapsed().as_secs_f64();
    micros.sort_by(f64::total_cmp);
    let mean = micros.iter().sum::<f64>() / micros.len() as f64;
    println!(
        "{{\"workload\":\"{workload}\",\"terms\":{terms},\"warmup\":{warmup},\"events\":{events},\
\"seconds\":{seconds:.6},\"pushes_per_s\":{:.0},\"us\":{{\"mean\":{mean:.3},\"p50\":{:.3},\
\"p95\":{:.3},\"p99\":{:.3},\"max\":{:.3}}},\"answered_one_state\":{answered},\"matched\":{}}}",
        f64::from(events) / seconds,
        quantile(&micros, 0.50),
        quantile(&micros, 0.95),
        quantile(&micros, 0.99),
        micros[micros.len() - 1],
        session.matched(),
    );
}
