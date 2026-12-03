//! spock in wasm (RFD0011): [`check`] for JavaScript, in Cloudflare Workers, Durable Objects
//! and browsers. It takes a spec's source and options as JSON, and gives the report
//! `spock check --json` gives, as JSON text, by the same code. There is no file system, so a
//! spec that uses another can't be checked yet.
//!
//! The engine runs the compiled code with the VM's loop here, on one worker, and takes no time
//! by its clock: a report's `seconds` is 0.

use serde::Deserialize;
use spock_engine::{Options, Outcome};
use spock_report::{Sources, json};
use spock_syntax::{Diagnostic, Span, line_col};
use wasm_bindgen::prelude::*;

/// The path a report gives a spec its options don't name.
const SPEC: &str = "spec.spock";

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

/// Checks a model of `source`, a `.spock` file's text, and returns the report
/// `spock check --json` prints. `options` is a JSON object of [`CheckOptions`], camel-cased:
/// `{"model": "small", "maxDistinct": 100000}`. Throws if `options` isn't one.
#[wasm_bindgen]
pub fn check(source: &str, options: &str) -> Result<String, JsError> {
    let options = options_of(options).map_err(|message| JsError::new(&message))?;
    Ok(check_report(source, &options))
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
    let (line, column) = line_col(source, span.lo);
    json::Location { file: path.to_owned(), line, column }
}
