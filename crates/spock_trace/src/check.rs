//! Checking a recorded trace against a spec, with spock's front end and engine. A rejection
//! is what `spock trace` prints for the same trace.

use std::{fmt, path::Path};

use spock_engine::trace::{Options, Outcome};
use spock_report::{Sources, TraceFile};

use crate::Trace;

/// What a rejection calls the trace, which has no file.
const TRACE: &str = "the trace";

/// A trace that a behavior of the model matches.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Matched {
    /// The lines checked.
    pub lines: usize,
    /// The most states the run could have been in at one line: 1 when every line pins the
    /// state down, more when the trace leaves the state open.
    pub most: usize,
}

/// Why a trace doesn't check: no behavior of the model matches it, or the spec or the trace
/// has an error. It prints what `spock trace` would, so a test that unwraps the check fails
/// with it.
pub struct Rejected {
    /// The line, from 1, that no behavior explains, or that has an error.
    pub line: Option<u32>,
    message: String,
}

impl Rejected {
    fn error(message: String) -> Rejected {
        Rejected { line: None, message }
    }
}

impl fmt::Display for Rejected {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl fmt::Debug for Rejected {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "\n{}", self.message)
    }
}

impl std::error::Error for Rejected {}

/// Checks `trace` against the model `model` of the spec at `spec`, or its only model: `Ok`
/// if some behavior of the model matches every line.
pub fn check(
    spec: impl AsRef<Path>,
    model: Option<&str>,
    trace: &Trace,
) -> Result<Matched, Rejected> {
    let path = spec.as_ref().display().to_string();
    let source = std::fs::read_to_string(spec.as_ref())
        .map_err(|err| Rejected::error(format!("can't read {path}: {err}")))?;
    let program = spock_types::load_all(&path, &source, model).map_err(|errors| {
        Rejected::error(spock_report::diagnostics(&errors, &path, &source, false))
    })?;
    let text = trace.text();
    let read = spock_types::trace(&program, TRACE, &text).map_err(|errors| {
        // The first bad line: a trace's errors are in line order.
        let line = errors.first().map(|e| text[..e.span.lo as usize].matches('\n').count() + 1);
        Rejected {
            line: line.map(|n| n as u32),
            message: spock_report::diagnostics(&errors, TRACE, &text, false),
        }
    })?;
    let report = spock_engine::validate(&program, &read, &Options::default());
    let sources = Sources { spec: &path, source: &source, program: &program, color: false };
    let file = TraceFile { path: TRACE, text: &text, trace: &read };
    let line = match &report.outcome {
        Outcome::Matches { .. } => {
            return Ok(Matched { lines: read.events.len(), most: report.most });
        }
        Outcome::InvariantViolated { at, .. }
        | Outcome::PropertyViolated { at, .. }
        | Outcome::Diverges { at, .. } => Some(file.line(*at)),
        Outcome::Error { at, .. } => at.map(|at| file.line(at)),
    };
    Err(Rejected { line, message: spock_report::trace(&sources, &file, &report) })
}
