//! `spock test [PATHS...]`: runs every model in the given `.spock` files and directories in
//! parallel, checking each against its `expect` setting (default `ok`).

use std::{
    fs,
    path::{Path, PathBuf},
    process::ExitCode,
    sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    time::Instant,
};

use serde::Serialize;
use spock_check::{Cache, Source};
use spock_engine::{Options, Outcome};
use spock_report::Sources;
use spock_types::Expect;

use crate::{SPEC_ERROR, in_color};

#[derive(clap::Args)]
pub struct TestArgs {
    /// `.spock` files or directories to search [default: current directory].
    paths: Vec<PathBuf>,
    /// Run only models whose `FILE MODEL` contains SUBSTR.
    #[arg(long, value_name = "SUBSTR")]
    filter: Option<String>,
    /// Run with at most N threads [default: one per core].
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u64).range(1..))]
    workers: Option<u64>,
    /// Stop any model with an error once N distinct states are found.
    #[arg(long, value_name = "N")]
    max_distinct: Option<u64>,
    /// Print the report as JSON.
    #[arg(long)]
    json: bool,
    /// Check without the cache.
    #[arg(long)]
    no_cache: bool,
    /// Keep the cache in DIR [default: $SPOCK_CACHE_DIR, else the user's cache directory].
    #[arg(long, value_name = "DIR")]
    cache_dir: Option<PathBuf>,
}

enum Task {
    /// A file that couldn't be read or parsed, or an explicit file with no models.
    FileError { spec: String, message: String, detail: String },
    /// One model of a parsed file.
    Model { spec: String, source: String, model: String },
}

struct CaseResult {
    spec: String,
    model: String,
    passed: bool,
    /// `None` when the file or model failed to load before checking.
    expected: Option<String>,
    actual: String,
    distinct: u64,
    generated: u64,
    depth: u32,
    seconds: f64,
    cached: bool,
    /// Diagnostic or counterexample shown when `!passed`.
    detail: Option<String>,
}

#[derive(Serialize)]
struct JsonReport {
    version: u32,
    passed: usize,
    failed: usize,
    seconds: f64,
    results: Vec<JsonCase>,
}

#[derive(Serialize)]
struct JsonCase {
    spec: String,
    model: String,
    passed: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    expected: Option<String>,
    actual: String,
    distinct: u64,
    generated: u64,
    depth: u32,
    seconds: f64,
    cached: bool,
}

pub fn run(args: TestArgs) -> ExitCode {
    let start = Instant::now();
    let roots = if args.paths.is_empty() { vec![PathBuf::from(".")] } else { args.paths };
    let files = match discover_files(&roots) {
        Ok(files) => files,
        Err(message) => {
            eprintln!("error: {message}");
            return ExitCode::from(SPEC_ERROR);
        }
    };
    let color = in_color(&std::io::stdout());
    let tasks = collect_tasks(&files, args.filter.as_deref(), color);
    if tasks.is_empty() {
        match &args.filter {
            Some(f) => eprintln!("no models match `{f}`"),
            None => eprintln!("no models found"),
        }
        return ExitCode::from(SPEC_ERROR);
    }

    let total_workers =
        args.workers.map_or_else(|| Options::default().workers, |n| n as usize).max(1);
    let jobs = tasks.len().min(total_workers);
    let per_model = (total_workers / jobs).max(1);
    let options = Options { workers: per_model, progress: false, max_distinct: args.max_distinct };
    let cache_path = if args.no_cache { None } else { args.cache_dir.or_else(Cache::default_path) };
    let cache = cache_path.as_deref().and_then(Cache::open);

    let next = AtomicUsize::new(0);
    let results: Vec<Mutex<Option<CaseResult>>> =
        (0..tasks.len()).map(|_| Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for _ in 0..jobs {
            scope.spawn(|| {
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= tasks.len() {
                        break;
                    }
                    let res = run_task(&tasks[i], &options, cache.as_ref(), color);
                    *results[i].lock().expect("slot lock") = Some(res);
                }
            });
        }
    });

    let results: Vec<CaseResult> = results
        .into_iter()
        .map(|slot| slot.into_inner().expect("slot").expect("task ran"))
        .collect();
    let elapsed = start.elapsed().as_secs_f64();
    let passed = results.iter().filter(|r| r.passed).count();
    let failed = results.len() - passed;

    if args.json {
        let json = JsonReport {
            version: 1,
            passed,
            failed,
            seconds: elapsed,
            results: results
                .into_iter()
                .map(|r| JsonCase {
                    spec: r.spec,
                    model: r.model,
                    passed: r.passed,
                    expected: r.expected,
                    actual: r.actual,
                    distinct: r.distinct,
                    generated: r.generated,
                    depth: r.depth,
                    seconds: r.seconds,
                    cached: r.cached,
                })
                .collect(),
        };
        println!("{}", serde_json::to_string_pretty(&json).expect("JSON report serializes"));
    } else {
        print_human(&results, passed, failed, elapsed, color);
    }

    if failed == 0 { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}

/// Discovered `.spock` files, each paired with whether it was named explicitly on the CLI.
fn discover_files(roots: &[PathBuf]) -> Result<Vec<(PathBuf, bool)>, String> {
    let mut found = Vec::new();
    for root in roots {
        if !root.exists() {
            return Err(format!("{}: no such file or directory", root.display()));
        }
        if root.is_file() {
            found.push((root.clone(), true));
        } else if root.is_dir() {
            let mut in_dir = Vec::new();
            walk_dir(root, &mut in_dir)?;
            in_dir.sort();
            found.extend(in_dir.into_iter().map(|p| (p, false)));
        }
    }
    Ok(found)
}

fn walk_dir(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("{}: {e}", dir.display()))?;
        let path = entry.path();
        let name = entry.file_name();
        let name = name.to_string_lossy();
        if path.is_dir() {
            if name.starts_with('.') || matches!(name.as_ref(), "target" | "node_modules" | "dist")
            {
                continue;
            }
            walk_dir(&path, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("spock") {
            out.push(path);
        }
    }
    Ok(())
}

fn collect_tasks(files: &[(PathBuf, bool)], filter: Option<&str>, color: bool) -> Vec<Task> {
    let mut tasks = Vec::new();
    for (path, explicit) in files {
        let spec = display_path(path);
        let source = match fs::read_to_string(path) {
            Ok(s) => s,
            Err(err) => {
                tasks.push(Task::FileError {
                    spec: spec.clone(),
                    message: err.to_string(),
                    detail: format!("{spec}: {err}\n"),
                });
                continue;
            }
        };
        let parsed = match spock_syntax::parse(&source) {
            Ok(f) => f,
            Err(diag) => {
                let detail =
                    spock_report::diagnostics(std::slice::from_ref(&diag), &spec, &source, color);
                tasks.push(Task::FileError { spec, message: diag.message, detail });
                continue;
            }
        };
        let models = spock_types::models(&parsed);
        if models.is_empty() {
            if *explicit {
                tasks.push(Task::FileError {
                    spec: spec.clone(),
                    message: "this file has no model".into(),
                    detail: format!("{spec}: this file has no model\n"),
                });
            }
            continue;
        }
        for model in models {
            let label = format!("{spec} {model}");
            if filter.is_some_and(|f| !label.contains(f)) {
                continue;
            }
            tasks.push(Task::Model { spec: spec.clone(), source: source.clone(), model });
        }
    }
    tasks
}

fn display_path(path: &Path) -> String {
    let s = path.to_string_lossy();
    s.strip_prefix("./").unwrap_or(&s).to_owned()
}

fn run_task(task: &Task, options: &Options, cache: Option<&Cache>, color: bool) -> CaseResult {
    match task {
        Task::FileError { spec, message, detail } => CaseResult {
            spec: spec.clone(),
            model: String::new(),
            passed: false,
            expected: None,
            actual: format!("error: {message}"),
            distinct: 0,
            generated: 0,
            depth: 0,
            seconds: 0.0,
            cached: false,
            detail: Some(detail.clone()),
        },
        Task::Model { spec, source, model } => {
            let loaded = match spock_types::load_with_expect(spec, source, Some(model)) {
                Ok(loaded) => loaded,
                Err(diagnostics) => {
                    let message = diagnostics[0].message.clone();
                    let detail = spock_report::diagnostics(&diagnostics, spec, source, color);
                    return CaseResult {
                        spec: spec.clone(),
                        model: model.clone(),
                        passed: false,
                        expected: None,
                        actual: format!("error: {message}"),
                        distinct: 0,
                        generated: 0,
                        depth: 0,
                        seconds: 0.0,
                        cached: false,
                        detail: Some(detail),
                    };
                }
            };
            let checked = spock_check::check(&loaded.program, options, cache);
            let cached = matches!(checked.source, Source::Cache { .. });
            let report = checked.report;
            let passed = matches_expect(&loaded.expect, &report.outcome);
            let actual = describe_outcome(&report.outcome);
            let detail = if passed {
                None
            } else {
                let sources = Sources { spec, source, program: &loaded.program, color };
                Some(spock_report::check(&sources, &report))
            };
            CaseResult {
                spec: spec.clone(),
                model: model.clone(),
                passed,
                expected: Some(loaded.expect.to_string()),
                actual,
                distinct: report.distinct,
                generated: report.generated,
                depth: report.depth,
                seconds: report.elapsed.as_secs_f64(),
                cached,
                detail,
            }
        }
    }
}

fn matches_expect(expect: &Expect, outcome: &Outcome) -> bool {
    match (expect, outcome) {
        (Expect::Ok, Outcome::Ok) => true,
        (Expect::Deadlock, Outcome::Deadlock { .. }) => true,
        (Expect::Assumption(want), Outcome::AssumptionViolated { name }) => {
            want.as_deref().is_none_or(|w| w == name)
        }
        (Expect::Invariant(want), Outcome::InvariantViolated { name, .. }) => {
            want.as_deref().is_none_or(|w| w == name)
        }
        (Expect::StepProperty(want), Outcome::PropertyViolated { name, .. }) => {
            want.as_deref().is_none_or(|w| w == name)
        }
        (Expect::Property(want), Outcome::TemporalViolated { name, .. }) => {
            want.as_deref().is_none_or(|w| w == name)
        }
        _ => false,
    }
}

fn describe_outcome(outcome: &Outcome) -> String {
    match outcome {
        Outcome::Ok => "ok".into(),
        Outcome::Deadlock { .. } => "deadlock".into(),
        Outcome::AssumptionViolated { name } => format!("assumption({name})"),
        Outcome::InvariantViolated { name, .. } => format!("invariant({name})"),
        Outcome::PropertyViolated { name, .. } => format!("step_property({name})"),
        Outcome::TemporalViolated { name, .. } => format!("property({name})"),
        Outcome::Error { message, .. } => format!("error: {message}"),
    }
}

fn print_human(results: &[CaseResult], passed: usize, failed: usize, elapsed: f64, color: bool) {
    let ok = if color { "\x1b[32mok\x1b[0m   " } else { "ok   " };
    let fail = if color { "\x1b[31mFAIL\x1b[0m " } else { "FAIL " };
    for r in results {
        let name =
            if r.model.is_empty() { r.spec.clone() } else { format!("{} {}", r.spec, r.model) };
        if r.passed {
            let note = if r.actual == "ok" {
                format!("{} distinct, {:.2} s", r.distinct, r.seconds)
            } else {
                format!("{}, {:.2} s", r.actual, r.seconds)
            };
            let cached = if r.cached { ", cached" } else { "" };
            println!("{ok} {name} ({note}{cached})");
        } else {
            match &r.expected {
                Some(expected) => println!("{fail} {name}: expected {expected}, got {}", r.actual),
                None => println!("{fail} {name}: {}", r.actual),
            }
            if let Some(detail) = &r.detail {
                for line in detail.lines() {
                    println!("      {line}");
                }
            }
        }
    }
    let noun = if results.len() == 1 { "model" } else { "models" };
    if failed == 0 {
        println!("🖖 {} {noun}: {passed} passed, 0 failed ({elapsed:.2} s)", results.len());
    } else {
        println!("{} {noun}: {passed} passed, {failed} failed ({elapsed:.2} s)", results.len());
    }
}
