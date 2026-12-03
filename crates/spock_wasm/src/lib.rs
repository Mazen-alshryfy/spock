//! spock in wasm (RFD0011): [`check`] and [`trace`] for JavaScript, in Cloudflare Workers,
//! Durable Objects and browsers. Each takes a spec's source and options as JSON, and gives the
//! report `spock check --json` or `spock trace --json` gives, as JSON text, by the same code.
//! There is no file system, so a spec that uses another can't be checked yet.
//!
//! The engine runs the compiled code with the VM's loop here, on one worker, and takes no time
//! by its clock: a report's `seconds` is 0.

use serde::Deserialize;
use spock_engine::{Options, Outcome, trace as engine_trace};
use spock_report::{Sources, TraceFile, json, json::TraceCoverage};
use spock_syntax::{Diagnostic, Span};
use wasm_bindgen::prelude::*;

/// The path a report gives a spec its options don't name.
const SPEC: &str = "spec.spock";
/// The path a report gives a trace its options don't name.
const TRACE: &str = "trace.jsonl";

/// How to check a spec: the options [`check`] takes, as a JSON object.
#[derive(Debug, Default, Deserialize)]
#[serde(default, deny_unknown_fields, rename_all = "camelCase")]
pub struct CheckOptions {
    /// The spec's path, as the report names it and its errors' locations do: `spec.spock`
    /// unless given.
    pub path: Option<String>,
    /// The model to check, which a spec with one model needn't name.
    pub model: Option<String>,
    /// Stop with an error once this many distinct states are found, after the level that
    /// finds them, as `--max-distinct` does.
    pub max_distinct: Option<u64>,
}

/// How to check a trace: the options [`trace`] takes, as a JSON object.
#[derive(Debug, Default, Deserialize)]
#[serde(default, deny_unknown_fields, rename_all = "camelCase")]
pub struct TraceOptions {
    /// The spec's path, as the report names it: `spec.spock` unless given.
    pub path: Option<String>,
    /// The trace's path, as the report names it: `trace.jsonl` unless given.
    pub trace_path: Option<String>,
    /// The model to check the trace against, which a spec with one model needn't name.
    pub model: Option<String>,
    /// Stop with an error when the run could be in more than this many states at one of the
    /// trace's events, as `--max-states` does: 1,000,000 unless given.
    pub max_states: Option<usize>,
}

/// Checks a model of `source`, a `.spock` file's text, and returns the report
/// `spock check --json` prints. `options` is a JSON object of [`CheckOptions`], camel-cased:
/// `{"model": "small", "maxDistinct": 100000}`. Throws if `options` isn't one.
#[wasm_bindgen]
pub fn check(source: &str, options: &str) -> Result<String, JsError> {
    let options = options_of(options).map_err(|message| JsError::new(&message))?;
    Ok(check_report(source, &options))
}

/// Checks `trace`, a trace of a system's run as `spock trace` reads one (JSON lines, or a
/// behavior as `--json` prints one), against a model of `source` (RFD0008), and returns the
/// report `spock trace --json` prints. `options` is a JSON object of [`TraceOptions`],
/// camel-cased. Throws if `options` isn't one.
#[wasm_bindgen]
pub fn trace(source: &str, trace: &str, options: &str) -> Result<String, JsError> {
    let options = options_of(options).map_err(|message| JsError::new(&message))?;
    Ok(trace_report(source, trace, &options))
}

/// The options in `json`, an object of camel-cased fields, or why they aren't.
pub fn options_of<T: for<'de> Deserialize<'de>>(json: &str) -> Result<T, String> {
    serde_json::from_str(json).map_err(|err| format!("the options: {err}"))
}

/// What [`check`] returns.
pub fn check_report(source: &str, options: &CheckOptions) -> String {
    let path = options.path.as_deref().unwrap_or(SPEC);
    let model = options.model.as_deref();
    let program = match spock_types::load_all(path, source, model) {
        Ok(program) => program,
        Err(diagnostics) => {
            let (message, location) = first_error(path, source, &diagnostics);
            return json::spec_error(path, model, message, location);
        }
    };
    let engine = Options { workers: 1, progress: false, max_distinct: options.max_distinct };
    let report = spock_engine::check(&program, &engine);
    let sources = Sources { spec: path, source, program: &program, color: false };
    let location = match &report.outcome {
        Outcome::Error { span: Some(span), .. } => span_location(&sources, *span),
        _ => None,
    };
    json::report(path, &program, &report, location)
}

/// What [`trace`] returns.
pub fn trace_report(source: &str, text: &str, options: &TraceOptions) -> String {
    let path = options.path.as_deref().unwrap_or(SPEC);
    let trace_path = options.trace_path.as_deref().unwrap_or(TRACE);
    let model = options.model.as_deref();
    let cannot = |message: &str, location: Option<json::Location>| {
        json::trace_error(path, model, trace_path, message, location)
    };
    let program = match spock_types::load_all(path, source, model) {
        Ok(program) => program,
        Err(diagnostics) => {
            let (message, location) = first_error(path, source, &diagnostics);
            return cannot(message, location);
        }
    };
    let trace = match spock_types::trace(&program, trace_path, text) {
        Ok(trace) => trace,
        Err(diagnostics) => {
            let first = &diagnostics[0];
            return cannot(&first.message, Some(location(trace_path, text, first.span)));
        }
    };
    let defaults = engine_trace::Options::default();
    let engine =
        engine_trace::Options { max_states: options.max_states.unwrap_or(defaults.max_states) };
    let report = spock_engine::validate(&program, &trace, &engine);
    let coverage = match &report.outcome {
        engine_trace::Outcome::Matches { behavior } => {
            Some(TraceCoverage::of(&program, &trace, behavior))
        }
        _ => None,
    };
    let sources = Sources { spec: path, source, program: &program, color: false };
    let file = TraceFile { path: trace_path, text, trace: &trace };
    let location = match &report.outcome {
        engine_trace::Outcome::Error { span: Some(span), .. } => span_location(&sources, *span),
        engine_trace::Outcome::Error { span: None, at: Some(at), .. } => {
            Some(location(trace_path, text, file.line_span(*at)))
        }
        _ => None,
    };
    let lines: Vec<u32> = trace.events.iter().map(|e| e.line).collect();
    json::trace_report(
        path,
        trace_path,
        &program,
        &lines,
        &report,
        location,
        coverage.as_ref(),
        &[],
    )
}

/// A report's error, from the first of `diagnostics`: its message, and where it is.
fn first_error<'d>(
    path: &str,
    source: &str,
    diagnostics: &'d [Diagnostic],
) -> (&'d str, Option<json::Location>) {
    let first = &diagnostics[0];
    let location = match &first.file {
        // In a file the spec uses, which there is no file system to read.
        Some(file) if file != path => None,
        _ => Some(location(path, source, first.span)),
    };
    (&first.message, location)
}

/// Where `span` is in the spec, for a report.
fn span_location(sources: &Sources, span: spock_ir::Span) -> Option<json::Location> {
    let (path, source) = sources.source(span)?;
    Some(location(&path, &source, Span { lo: span.lo, hi: span.hi }))
}

fn location(path: &str, source: &str, span: Span) -> json::Location {
    json::Location::at(path, source, span.lo)
}
