//! Checking a recorded trace against a spec, with spock's front end and engine. A rejection
//! is what `spock trace` prints for the same trace.

use std::{fmt, path::Path};

use spock_engine::trace::{Options, Outcome};
use spock_report::{Sources, TraceFile};

use crate::Trace;

/// What a rejection calls an in-memory trace, which has no file.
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
    let text = trace.text();
    let label = trace.path().map(|p| p.display().to_string());
    check_text(spec.as_ref(), model, label.as_deref().unwrap_or(TRACE), &text)
}

/// Checks raw NDJSON / spock-syntax trace text against `spec` and `model`.
pub fn check_str(
    spec: impl AsRef<Path>,
    model: Option<&str>,
    trace_text: &str,
) -> Result<Matched, Rejected> {
    check_text(spec.as_ref(), model, TRACE, trace_text)
}

/// Reads a `.jsonl` trace file (e.g. written by [`Trace::to_file`] or [`Trace::for_test`])
/// and checks it against `spec` and `model`.
pub fn check_file(
    spec: impl AsRef<Path>,
    model: Option<&str>,
    trace_path: impl AsRef<Path>,
) -> Result<Matched, Rejected> {
    let trace_display = trace_path.as_ref().display().to_string();
    let text = std::fs::read_to_string(trace_path.as_ref())
        .map_err(|err| Rejected::error(format!("can't read {trace_display}: {err}")))?;
    check_text(spec.as_ref(), model, &trace_display, &text)
}

fn check_text(
    spec: &Path,
    model: Option<&str>,
    trace_label: &str,
    text: &str,
) -> Result<Matched, Rejected> {
    let path = spec.display().to_string();
    let source = std::fs::read_to_string(spec)
        .map_err(|err| Rejected::error(format!("can't read {path}: {err}")))?;
    let program = spock_types::load_all(&path, &source, model).map_err(|errors| {
        Rejected::error(spock_report::diagnostics(&errors, &path, &source, false))
    })?;
    let read = spock_types::trace(&program, trace_label, text).map_err(|errors| {
        // The first bad line: a trace's errors are in line order.
        let line = errors.first().map(|e| text[..e.span.lo as usize].matches('\n').count() + 1);
        Rejected {
            line: line.map(|n| n as u32),
            message: spock_report::diagnostics(&errors, trace_label, text, false),
        }
    })?;
    let report = spock_engine::validate(&program, &read, &Options::default());
    let sources = Sources { spec: &path, source: &source, program: &program, color: false };
    let file = TraceFile { path: trace_label, text, trace: &read };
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
