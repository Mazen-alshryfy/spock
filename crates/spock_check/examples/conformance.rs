//! Checks the exhaustive-search models of the tlaplus/Examples corpus and compares spock's
//! results with the ones TLC recorded in the corpus's manifests (RFD0001, Validation).
//!
//! cargo gc run --release -p spock_check --example conformance -- <Examples checkout>
//!     [--max-runtime SECONDS] [--max-distinct N] [--filter TEXT] [--workers N] [--verbose]
//!     [--via-spock] [--engine auto|compiled|interp]
//!
//! `--via-spock` imports each model as `.spock` (`spock import`) into a temporary directory and
//! checks the import, so a pass says the import kept TLC's answers (RFD0003, Invariants).
//!
//! `--engine compiled` checks each model with the compiled engine (RFD0004) and reports a model
//! it doesn't support as unsupported; `auto` checks that one with the interpreter.
//!
//! `--max-runtime` skips the models TLC took longer than that to check, by the manifests.
//!
//! A model passes when spock's verdict is TLC's and, for models TLC checked to the end, the
//! distinct and generated counts and the depth are TLC's too.
//!
//! The manifests were recorded with several workers, and TLC's depth is then an estimate
//! (`TLCTrace.getLevel`). With `--tlc tla2tools.jar`, a model whose counts differ from its
//! manifest is checked again by TLC with one worker, whose counts are exact, and spock is
//! compared with those. `--java` names the java to run it with. TLC finds the modules it
//! doesn't ship on its class path, as in the corpus's CI (`.github/scripts/tla_utils.py`):
//! `--community-modules` names CommunityModules-deps.jar, and `--tlapm-library` tlapm's
//! `library/`, which has `TLAPS.tla`. The corpus's CI runs TLC's rolling release.

use std::{
    panic::AssertUnwindSafe,
    path::{Path, PathBuf},
    process::ExitCode,
    time::Instant,
};

use serde_json::Value as Json;
use spock_check::{Options, Outcome, Report, check, thousands};
use spock_eval::{LoadErrorKind, Model};

struct Case {
    module: PathBuf,
    config: PathBuf,
    name: String,
    result: String,
    distinct: Option<u64>,
    total: Option<u64>,
    depth: Option<u64>,
    /// How long TLC took, in seconds, when the corpus recorded it.
    runtime: Option<u64>,
}

#[derive(Default)]
struct Tally {
    pass: Vec<String>,
    fail: Vec<String>,
    unsupported: Vec<String>,
    error: Vec<String>,
}

fn main() -> ExitCode {
    let mut args = std::env::args().skip(1);
    let mut root = None;
    let mut max_distinct = u64::MAX;
    let mut max_runtime = None;
    let mut filter = None;
    let mut verbose = false;
    let mut via_spock = false;
    let mut tlc: Option<Tlc> = None;
    let mut java = PathBuf::from("java");
    let mut class_path = Vec::new();
    let mut options = Options::default();
    let mut engine = "interp".to_string();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--max-distinct" => {
                max_distinct = args.next().and_then(|n| n.parse().ok()).expect("a number")
            }
            "--max-runtime" => {
                max_runtime =
                    Some(args.next().and_then(|n| n.parse::<u64>().ok()).expect("a number"))
            }
            "--filter" => filter = args.next(),
            "--workers" => {
                options.workers = args.next().and_then(|n| n.parse().ok()).expect("a number")
            }
            "--verbose" => verbose = true,
            "--via-spock" => via_spock = true,
            "--engine" => engine = args.next().expect("an engine"),
            "--tlc" => {
                tlc = args.next().map(|jar| Tlc {
                    jar: PathBuf::from(jar),
                    java: PathBuf::new(),
                    class_path: Vec::new(),
                })
            }
            "--java" => java = args.next().map(PathBuf::from).expect("a path"),
            "--community-modules" | "--tlapm-library" => {
                class_path.push(args.next().map(PathBuf::from).expect("a path"))
            }
            _ => root = Some(PathBuf::from(arg)),
        }
    }
    let Some(root) = root else {
        eprintln!(
            "usage: conformance <Examples checkout> [--max-runtime SECONDS] [--max-distinct N] [--filter TEXT] [--workers N] [--verbose]"
        );
        return ExitCode::from(2);
    };

    if let Some(tlc) = &mut tlc {
        tlc.java = java;
        tlc.class_path = class_path;
    }
    let mut cases = read_cases(&root);
    cases.retain(|c| c.distinct.unwrap_or(0) <= max_distinct);
    if let Some(max) = max_runtime {
        cases.retain(|c| c.runtime.is_some_and(|runtime| runtime <= max));
    }
    if let Some(filter) = &filter {
        cases.retain(|c| c.name.contains(filter.as_str()));
    }
    let mut tally = Tally::default();
    let started = Instant::now();
    for case in &cases {
        let case_started = Instant::now();
        // Twice TLC's count stops a run that went wrong. Without a count to go by, only
        // --max-distinct stops one.
        options.max_distinct = match case.distinct {
            Some(expected) => Some(expected.saturating_mul(2) + 10_000),
            None => (max_distinct != u64::MAX).then_some(max_distinct),
        };
        let run = std::panic::catch_unwind(AssertUnwindSafe(|| {
            let loaded = if via_spock {
                load_via_spock(case)
            } else {
                Model::load_files(&case.module, Some(&case.config))
            };
            loaded.and_then(|model| {
                let report = match engine.as_str() {
                    "interp" => check(&model, &options),
                    _ => match spock_engine::check(&model, &options) {
                        Ok(report) => report,
                        Err(_) if engine == "auto" => check(&model, &options),
                        Err(why) => {
                            return Err(spock_eval::LoadError::unsupported(format!(
                                "{why}, in the compiled engine"
                            )));
                        }
                    },
                };
                Ok((report, model.unchecked.clone()))
            })
        }));
        let seconds = case_started.elapsed().as_secs_f64();
        let line = match run {
            Err(_) => {
                tally.error.push(case.name.clone());
                format!("ERROR {}: spock panicked", case.name)
            }
            Ok(Err(err)) if err.kind == LoadErrorKind::Unsupported => {
                tally.unsupported.push(case.name.clone());
                format!("UNSUPPORTED {}: {err}", case.name)
            }
            Ok(Err(err)) => {
                tally.error.push(case.name.clone());
                format!("ERROR {}: {err}", case.name)
            }
            // Spock doesn't check liveness yet, so it can't find what TLC found.
            Ok(Ok((report, unchecked)))
                if case.result == "liveness failure"
                    && !unchecked.is_empty()
                    && matches!(report.outcome, Outcome::Ok) =>
            {
                tally.unsupported.push(case.name.clone());
                format!(
                    "UNSUPPORTED {}: TLC found a liveness violation, and spock doesn't check liveness yet",
                    case.name
                )
            }
            Ok(Ok((report, unchecked))) => match agrees(case, &report, tlc.as_ref()) {
                Ok(()) => {
                    tally.pass.push(case.name.clone());
                    let note = if unchecked.is_empty() {
                        String::new()
                    } else {
                        format!(" (unchecked: {})", unchecked.join(", "))
                    };
                    format!("PASS {} {}{note} {seconds:.2}s", case.name, counts(&report))
                }
                Err(why) => {
                    tally.fail.push(case.name.clone());
                    format!("FAIL {}: {why} {seconds:.2}s", case.name)
                }
            },
        };
        if verbose || !line.starts_with("PASS") {
            println!("{line}");
        } else {
            println!("{}", line.lines().next().unwrap_or_default());
        }
    }
    println!(
        "\n{} models in {:.1}s: {} pass, {} fail, {} unsupported, {} errors",
        cases.len(),
        started.elapsed().as_secs_f64(),
        tally.pass.len(),
        tally.fail.len(),
        tally.unsupported.len(),
        tally.error.len()
    );
    if tally.fail.is_empty() && tally.error.is_empty() {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

/// The case's model, imported as `.spock` into a temporary directory and loaded from there.
fn load_via_spock(case: &Case) -> Result<Model, spock_eval::LoadError> {
    let modules = spock_eval::import::import(&case.module, std::slice::from_ref(&case.config))?;
    let dir = tempfile::tempdir().map_err(|err| spock_eval::LoadError::new(err.to_string()))?;
    let stem = case.module.file_stem().unwrap_or_default();
    let path = dir.path().join(stem).with_extension("spock");
    std::fs::write(&path, spock_syntax::print_spock(&modules))
        .map_err(|err| spock_eval::LoadError::new(err.to_string()))?;
    // The model lives as long as the program: its directory may go.
    Model::load_spock(&path, None)
}

/// TLC, to recheck a model with one worker.
struct Tlc {
    jar: PathBuf,
    java: PathBuf,
    /// Where TLC finds the modules it doesn't ship, after its own jar, so its standard
    /// modules win over tlapm's copies.
    class_path: Vec<PathBuf>,
}

impl Tlc {
    /// Whether spock's counts are the ones TLC reports with one worker.
    fn recheck(&self, case: &Case, report: &Report, why: String) -> Result<(), String> {
        static RUNS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let run = RUNS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        // TLC refuses a metadir an earlier run left behind.
        let meta = std::env::temp_dir().join(format!("spock-tlc-{}-{run}", std::process::id()));
        let class_path = std::env::join_paths(std::iter::once(&self.jar).chain(&self.class_path))
            .map_err(|err| format!("{why}; TLC's class path: {err}"))?;
        let output = std::process::Command::new(&self.java)
            .arg("-XX:+UseParallelGC")
            .arg("-cp")
            .arg(class_path)
            .arg("tlc2.TLC")
            .args(["-workers", "1", "-lncheck", "final", "-cleanup", "-metadir"])
            .arg(&meta)
            .arg("-config")
            .arg(&case.config)
            .arg(&case.module)
            .output()
            .map_err(|err| format!("{why}; running TLC failed: {err}"));
        let _ = std::fs::remove_dir_all(&meta);
        let output = output?;
        let stdout = String::from_utf8_lossy(&output.stdout);
        let number = |line: &str, before: &str| -> Option<u64> {
            let end = line.find(before)?;
            line[..end].split_whitespace().last()?.replace(',', "").parse().ok()
        };
        let mut tlc = (None, None, None);
        for line in stdout.lines() {
            if line.contains("states generated,") && line.contains("distinct states found") {
                tlc.0 = number(line, " distinct states found");
                tlc.1 = number(line, " states generated");
            }
            if let Some(depth) =
                line.strip_prefix("The depth of the complete state graph search is ")
            {
                tlc.2 = depth.trim_end_matches('.').parse().ok();
            }
        }
        if tlc == (None, None, None) {
            let tail: Vec<&str> = stdout.lines().rev().take(6).collect();
            let tail: Vec<&str> = tail.into_iter().rev().collect();
            return Err(format!(
                "{why}; TLC with one worker reported no counts:\n  {}",
                tail.join("\n  ")
            ));
        }
        let spock = (Some(report.distinct), Some(report.generated), Some(u64::from(report.depth)));
        if tlc == spock { Ok(()) } else { Err(format!("{why}; TLC with one worker: {tlc:?}")) }
    }
}

/// Whether spock's verdict and counts are TLC's. One-worker TLC decides where the manifest's
/// counts differ, since several workers make TLC's depth an estimate, and where the manifest
/// has no counts.
fn agrees(case: &Case, report: &Report, tlc: Option<&Tlc>) -> Result<(), String> {
    let success = case.result == "success";
    match (compare(case, report), tlc) {
        (Err(why), Some(tlc)) if success && !why.starts_with("error") => {
            tlc.recheck(case, report, why)
        }
        (Ok(()), Some(tlc)) if success && (case.distinct.is_none() || case.total.is_none()) => {
            tlc.recheck(case, report, "the manifest has no counts".to_string())
        }
        (verdict, _) => verdict,
    }
}

fn counts(report: &Report) -> String {
    format!("{}/{}/{}", thousands(report.distinct), thousands(report.generated), report.depth)
}

/// Whether spock agrees with TLC on this model.
fn compare(case: &Case, report: &Report) -> Result<(), String> {
    // The names the corpus gives TLC's exit codes (`tla_utils.resolve_tlc_exit_code`).
    let verdict = match &report.outcome {
        Outcome::Error { message, .. } => return Err(format!("error: {message}")),
        outcome => match outcome.exit_code() {
            0 => "success",
            10 => "assumption failure",
            11 => "deadlock failure",
            12 => "safety failure",
            _ => "liveness failure",
        },
    };
    if verdict != case.result {
        return Err(format!(
            "TLC's result is {}, spock's is {verdict} ({})",
            case.result,
            counts(report)
        ));
    }
    if case.result != "success" {
        return Ok(());
    }
    let mut wrong = Vec::new();
    let mut expect = |what: &str, tlc: Option<u64>, spock: u64| {
        if let Some(tlc) = tlc
            && tlc != spock
        {
            wrong.push(format!("{what} {} (TLC: {})", thousands(spock), thousands(tlc)));
        }
    };
    expect("distinct", case.distinct, report.distinct);
    expect("generated", case.total, report.generated);
    expect("depth", case.depth, u64::from(report.depth));
    if wrong.is_empty() { Ok(()) } else { Err(wrong.join(", ")) }
}

/// `"00:01:30"` as 90.
fn seconds(hms: &str) -> Option<u64> {
    let mut total = 0;
    for part in hms.split(':') {
        total = total * 60 + part.parse::<u64>().ok()?;
    }
    Some(total)
}

fn read_cases(root: &Path) -> Vec<Case> {
    let mut cases = Vec::new();
    let mut dirs: Vec<PathBuf> = std::fs::read_dir(root.join("specifications"))
        .expect("an Examples checkout")
        .filter_map(|entry| entry.ok().map(|e| e.path()))
        .collect();
    dirs.sort();
    for dir in dirs {
        let Ok(source) = std::fs::read_to_string(dir.join("manifest.json")) else {
            continue;
        };
        let manifest: Json = serde_json::from_str(&source).expect("a manifest");
        for module in manifest["modules"].as_array().into_iter().flatten() {
            let module_path = root.join(module["path"].as_str().unwrap_or_default());
            for model in module["models"].as_array().into_iter().flatten() {
                // An unknown result has nothing to compare with.
                if model["mode"].as_str() != Some("exhaustive search")
                    || model["result"].as_str() == Some("unknown")
                {
                    continue;
                }
                let config = model["path"].as_str().unwrap_or_default();
                cases.push(Case {
                    module: module_path.clone(),
                    config: root.join(config),
                    name: config.trim_start_matches("specifications/").to_string(),
                    result: model["result"].as_str().unwrap_or("unknown").to_string(),
                    distinct: model["distinctStates"].as_u64(),
                    total: model["totalStates"].as_u64(),
                    depth: model["stateDepth"].as_u64(),
                    runtime: model["runtime"].as_str().and_then(seconds),
                });
            }
        }
    }
    cases
}
