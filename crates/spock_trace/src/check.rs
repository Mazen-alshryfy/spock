//! Checking recorded traces and specs in-process with spock's front end and engine.
//!
//! Rejections format identically to `spock trace`, so `cargo test` failures show the exact
//! trace line, nearest spec transition, and mismatching state fields.

use std::{
    collections::BTreeSet,
    fmt,
    path::{Path, PathBuf},
};

use spock_engine::{
    Outcome as CheckOutcome,
    trace::{Options, Outcome},
};
use spock_report::{Sources, TraceFile};

use crate::{AsTrace, Trace};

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
    /// Distinct spec action names exercised by the matched behavior.
    pub actions: BTreeSet<String>,
    /// All action names declared in the spec, in declaration order.
    pub spec_actions: Vec<String>,
}

/// Summary returned by [`check_dir`] when every `.jsonl` trace in a directory conforms.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DirReport {
    /// Number of `.jsonl` trace files validated.
    pub files: usize,
    /// Total trace lines checked across all files.
    pub lines: usize,
    /// Maximum candidate states across all files.
    pub most: usize,
    /// Union of spec actions exercised across all trace files.
    pub actions: BTreeSet<String>,
    /// All action names declared in the spec, in declaration order.
    pub spec_actions: Vec<String>,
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

/// A reusable `(spec, model)` pair for a `cargo test` module.
///
/// ```no_run
/// const COUNTER: spock_trace::Spec<'static> =
///     spock_trace::Spec::new("specs/counter.spock", Some("two"));
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Spec<'a> {
    pub path: &'a str,
    pub model: Option<&'a str>,
}

impl<'a> Spec<'a> {
    /// Binds a spec path and optional model name (usable in `const` items).
    pub const fn new(path: &'a str, model: Option<&'a str>) -> Self {
        Self { path, model }
    }

    /// Binds a spec path that declares a single model.
    pub const fn only(path: &'a str) -> Self {
        Self { path, model: None }
    }

    /// Checks a recorded trace or collector guard against this spec.
    pub fn check(&self, trace: &impl AsTrace) -> Result<Matched, Rejected> {
        check(self.path, self.model, trace.as_trace())
    }

    /// Asserts that `trace` conforms to this spec, panicking at the caller with spock's
    /// divergence report on failure.
    #[track_caller]
    pub fn assert_conforms(&self, trace: &impl AsTrace) -> Matched {
        assert_conforms(self.path, self.model, trace)
    }

    /// Asserts that `trace` is rejected by this spec (useful for negative conformance tests).
    #[track_caller]
    pub fn assert_diverges(&self, trace: &impl AsTrace) -> Rejected {
        assert_diverges(self.path, self.model, trace)
    }

    /// Checks a `.jsonl` trace file on disk against this spec.
    pub fn check_file(&self, trace_path: impl AsRef<Path>) -> Result<Matched, Rejected> {
        check_file(self.path, self.model, trace_path)
    }

    /// Checks every `.jsonl` trace file in `dir` against this spec.
    pub fn check_dir(&self, dir: impl AsRef<Path>) -> Result<DirReport, Rejected> {
        check_dir(self.path, self.model, dir)
    }

    /// Runs spock's explicit-state model checker on this spec/model inside `cargo test`.
    pub fn check_model(&self) -> Result<spock_engine::Report, Rejected> {
        check_model(self.path, self.model)
    }

    /// Asserts that this spec/model passes model checking cleanly inside `cargo test`.
    #[track_caller]
    pub fn assert_model_ok(&self) -> spock_engine::Report {
        assert_model_ok(self.path, self.model)
    }
}

/// Optional drop-time conformance check attached to a collector guard.
#[cfg(any(feature = "tracing", feature = "log"))]
pub(crate) struct DropExpectation {
    spec: PathBuf,
    model: Option<String>,
}

#[cfg(any(feature = "tracing", feature = "log"))]
impl DropExpectation {
    pub(crate) fn new(spec: impl AsRef<Path>, model: Option<&str>) -> Self {
        Self { spec: spec.as_ref().to_path_buf(), model: model.map(str::to_owned) }
    }

    pub(crate) fn verify(&self, trace: &Trace) -> Result<Matched, Rejected> {
        check(&self.spec, self.model.as_deref(), trace)
    }

    pub(crate) fn verify_on_drop(&self, trace: &Trace) {
        // Avoid double-panicking when an earlier assertion in the test already failed.
        if std::thread::panicking() {
            return;
        }
        if let Err(err) = self.verify(trace) {
            panic!("spock trace conformance failed:\n{err}");
        }
    }
}

/// Resolves a spec path relative to `cwd`, or walks up from `CARGO_MANIFEST_DIR` / `cwd` so
/// `"specs/foo.spock"` works identically from a Cargo workspace root or a member crate.
pub(crate) fn resolve_spec_path(spec: &Path) -> PathBuf {
    if spec.is_absolute() || spec.exists() {
        return spec.to_path_buf();
    }
    let mut roots = Vec::new();
    if let Some(manifest) = std::env::var_os("CARGO_MANIFEST_DIR") {
        roots.push(PathBuf::from(manifest));
    }
    if let Ok(cwd) = std::env::current_dir() {
        roots.push(cwd);
    }
    for root in roots {
        let mut dir = Some(root.as_path());
        while let Some(cur) = dir {
            let candidate = cur.join(spec);
            if candidate.exists() {
                return candidate;
            }
            dir = cur.parent();
        }
    }
    spec.to_path_buf()
}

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

/// Validates every `.jsonl` file inside `dir` (sorted by filename) against `spec` and `model`.
///
/// Useful for continuous CI conformance checks over a directory populated via
/// `SPOCK_TRACE_DIR=... cargo test`.
pub fn check_dir(
    spec: impl AsRef<Path>,
    model: Option<&str>,
    dir: impl AsRef<Path>,
) -> Result<DirReport, Rejected> {
    let dir_path = dir.as_ref();
    let entries = std::fs::read_dir(dir_path)
        .map_err(|err| Rejected::error(format!("can't read {}: {err}", dir_path.display())))?;
    let mut files: Vec<PathBuf> = Vec::new();
    for entry in entries {
        let entry = entry
            .map_err(|err| Rejected::error(format!("can't list {}: {err}", dir_path.display())))?;
        let path = entry.path();
        if path.extension().and_then(|e| e.to_str()) == Some("jsonl") {
            files.push(path);
        }
    }
    files.sort();
    if files.is_empty() {
        return Err(Rejected::error(format!(
            "no .jsonl trace files found in {}",
            dir_path.display()
        )));
    }

    let resolved = resolve_spec_path(spec.as_ref());
    let path_str = resolved.display().to_string();
    let source = std::fs::read_to_string(&resolved)
        .map_err(|err| Rejected::error(format!("can't read {path_str}: {err}")))?;
    let program = spock_types::load_all(&path_str, &source, model).map_err(|errors| {
        Rejected::error(spock_report::diagnostics(&errors, &path_str, &source, false))
    })?;
    let spec_actions: Vec<String> = program.actions.iter().map(|a| a.name.clone()).collect();

    let sources = Sources { spec: &path_str, source: &source, program: &program, color: false };
    let mut total_lines = 0usize;
    let mut max_most = 0usize;
    let mut all_actions = BTreeSet::new();
    for file_path in &files {
        let label = file_path.display().to_string();
        let text = std::fs::read_to_string(file_path)
            .map_err(|err| Rejected::error(format!("can't read {label}: {err}")))?;
        let matched = check_loaded(&sources, &label, &text)?;
        total_lines += matched.lines;
        max_most = max_most.max(matched.most);
        all_actions.extend(matched.actions);
    }

    Ok(DirReport {
        files: files.len(),
        lines: total_lines,
        most: max_most,
        actions: all_actions,
        spec_actions,
    })
}

/// Runs spock's compiled model checker on `spec` (and `model`, or its only model) in-process.
pub fn check_model(
    spec: impl AsRef<Path>,
    model: Option<&str>,
) -> Result<spock_engine::Report, Rejected> {
    let resolved = resolve_spec_path(spec.as_ref());
    let path_str = resolved.display().to_string();
    let source = std::fs::read_to_string(&resolved)
        .map_err(|err| Rejected::error(format!("can't read {path_str}: {err}")))?;
    let program = spock_types::load_all(&path_str, &source, model).map_err(|errors| {
        Rejected::error(spock_report::diagnostics(&errors, &path_str, &source, false))
    })?;
    let report = spock_engine::check(&program, &spock_engine::Options::default());
    if matches!(report.outcome, CheckOutcome::Ok) {
        return Ok(report);
    }
    let sources = Sources { spec: &path_str, source: &source, program: &program, color: false };
    Err(Rejected::error(spock_report::check(&sources, &report)))
}

/// Asserts that `spec` / `model` passes model checking cleanly inside `cargo test`.
#[track_caller]
pub fn assert_model_ok(spec: impl AsRef<Path>, model: Option<&str>) -> spock_engine::Report {
    match check_model(spec, model) {
        Ok(report) => report,
        Err(err) => panic!("spock model check failed:\n{err}"),
    }
}

/// Asserts that `trace` conforms to `spec` / `model`, panicking at the caller on divergence.
#[track_caller]
pub fn assert_conforms(
    spec: impl AsRef<Path>,
    model: Option<&str>,
    trace: &impl AsTrace,
) -> Matched {
    match check(spec, model, trace.as_trace()) {
        Ok(matched) => matched,
        Err(err) => panic!("spock trace conformance failed:\n{err}"),
    }
}

/// Asserts that `trace` is rejected by `spec` / `model`, returning the [`Rejected`] details.
#[track_caller]
pub fn assert_diverges(
    spec: impl AsRef<Path>,
    model: Option<&str>,
    trace: &impl AsTrace,
) -> Rejected {
    match check(&spec, model, trace.as_trace()) {
        Err(rejected) => rejected,
        Ok(matched) => panic!(
            "expected trace to diverge from {}, but all {} line(s) matched",
            spec.as_ref().display(),
            matched.lines,
        ),
    }
}

fn check_text(
    spec: &Path,
    model: Option<&str>,
    trace_label: &str,
    text: &str,
) -> Result<Matched, Rejected> {
    let resolved = resolve_spec_path(spec);
    let path = resolved.display().to_string();
    let source = std::fs::read_to_string(&resolved)
        .map_err(|err| Rejected::error(format!("can't read {path}: {err}")))?;
    let program = spock_types::load_all(&path, &source, model).map_err(|errors| {
        Rejected::error(spock_report::diagnostics(&errors, &path, &source, false))
    })?;
    let sources = Sources { spec: &path, source: &source, program: &program, color: false };
    check_loaded(&sources, trace_label, text)
}

fn check_loaded(sources: &Sources<'_>, trace_label: &str, text: &str) -> Result<Matched, Rejected> {
    let program = sources.program;
    let read = spock_types::trace(program, trace_label, text).map_err(|errors| {
        // The first bad line: a trace's errors are in line order.
        let line = errors.first().map(|e| text[..e.span.lo as usize].matches('\n').count() + 1);
        Rejected {
            line: line.map(|n| n as u32),
            message: spock_report::diagnostics(&errors, trace_label, text, false),
        }
    })?;
    let report = spock_engine::validate(program, &read, &Options::default());
    let file = TraceFile { path: trace_label, text, trace: &read };
    let line = match &report.outcome {
        Outcome::Matches { behavior } => {
            let mut actions = BTreeSet::new();
            for step in behavior {
                if let Some(action_id) = step.state.action {
                    actions.insert(program.actions[action_id.index()].name.clone());
                }
            }
            let spec_actions = program.actions.iter().map(|a| a.name.clone()).collect();
            return Ok(Matched {
                lines: read.events.len(),
                most: report.most,
                actions,
                spec_actions,
            });
        }
        Outcome::InvariantViolated { at, .. }
        | Outcome::PropertyViolated { at, .. }
        | Outcome::Diverges { at, .. } => Some(file.line(*at)),
        Outcome::Error { at, .. } => at.map(|at| file.line(at)),
    };
    Err(Rejected { line, message: spock_report::trace(sources, &file, &report) })
}
