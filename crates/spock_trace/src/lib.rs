//! Record a run of your system as a trace, and check it against the system's spock spec
//! (RFD0008).
//!
//! The code under test records each step it takes, in the spec's terms: the action, its
//! arguments after `self`, and what the code sees of the state after it. A test then checks
//! the trace: it passes if some behavior of the spec's model matches every line, and fails
//! at the first line no behavior explains, saying why.
//!
//! ```no_run
//! use serde_json::json;
//!
//! let trace = spock_trace::Trace::new();
//! trace.init(json!({ "x": 0, "done": [] }));
//! trace.step("incr", ["a"], json!({ "x": 1 }));
//! spock_trace::check("specs/counter.spock", Some("two"), &trace).unwrap();
//! ```
//!
//! A line may leave out any field, and say one key of a map with a path: `"pc[a]"`. A field
//! left out can be anything the spec allows.
//!
//! The order of the lines is the order of the calls. A step of a concurrent system must be
//! recorded while the code still holds whatever makes the step atomic, such as its lock:
//! then no other step can come between the change and its line.

use std::{
    fs::File,
    io::{self, Write},
    path::Path,
    sync::{Arc, Mutex},
};

use serde::Serialize;
use serde_json::Value;

#[cfg(feature = "check")]
mod check;
#[cfg(feature = "check")]
pub use check::{Matched, Rejected, check};

/// A trace being recorded. Cloning it shares it, so every thread can record into one.
#[derive(Clone, Default)]
pub struct Trace {
    inner: Arc<Mutex<Inner>>,
}

#[derive(Default)]
struct Inner {
    lines: Vec<String>,
    file: Option<File>,
}

impl Trace {
    pub fn new() -> Trace {
        Trace::default()
    }

    /// A trace that also writes each line to the file at `path` as it records it, for
    /// `spock trace` to check.
    pub fn to_file(path: impl AsRef<Path>) -> io::Result<Trace> {
        let trace = Trace::new();
        trace.lock().file = Some(File::create(path)?);
        Ok(trace)
    }

    /// The initial state, as far as the code sees it: the first line.
    pub fn init(&self, state: impl Serialize) {
        self.record(None, state);
    }

    /// A step of the spec's action `action`, its name or its last part (`write`), with its
    /// arguments after `self`, and what the code sees of the state after it. The arguments
    /// are a list, or one value for an action of one argument, or `()` for none.
    pub fn step(&self, action: &str, args: impl Serialize, state: impl Serialize) {
        let args = match json(args) {
            Value::Null => Value::Array(Vec::new()),
            Value::Array(args) => Value::Array(args),
            arg => Value::Array(vec![arg]),
        };
        self.record(Some((action, args)), state);
    }

    /// A step the code doesn't name: any step of the spec's `next`, or none, that leaves the
    /// state as the code sees it.
    pub fn saw(&self, state: impl Serialize) {
        self.record(None, state);
    }

    /// The lines recorded so far, each a JSON object.
    pub fn lines(&self) -> Vec<String> {
        self.lock().lines.clone()
    }

    /// The trace as `spock trace` reads it: a line each.
    pub fn text(&self) -> String {
        let inner = self.lock();
        let mut text = String::with_capacity(inner.lines.iter().map(|l| l.len() + 1).sum());
        for line in &inner.lines {
            text.push_str(line);
            text.push('\n');
        }
        text
    }

    fn record(&self, action: Option<(&str, Value)>, state: impl Serialize) {
        let mut line = serde_json::Map::new();
        if let Some((name, args)) = action {
            line.insert("action".into(), Value::String(name.into()));
            line.insert("args".into(), args);
        }
        match json(state) {
            Value::Null => {}
            state => {
                line.insert("state".into(), state);
            }
        }
        let line = Value::Object(line).to_string();
        let mut inner = self.lock();
        if let Some(file) = &mut inner.file {
            // A trace that can't be written fails its check later for being short.
            let _ = writeln!(file, "{line}");
        }
        inner.lines.push(line);
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, Inner> {
        // A thread that panicked while recording leaves whole lines behind it.
        self.inner.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
    }
}

fn json(value: impl Serialize) -> Value {
    serde_json::to_value(value).expect("a trace's values serialize to JSON")
}
