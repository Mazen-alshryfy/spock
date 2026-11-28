//! Checks the exhaustive-search models of the tlaplus/Examples corpus and compares spock's
//! results with the ones TLC recorded in the corpus's manifests (RFD0001, Validation).
//!
//! cargo gc run --release -p spock_check --example conformance -- <Examples checkout>
//!     [--max-runtime SECONDS] [--max-distinct N] [--filter TEXT] [--workers N] [--verbose]
//!
//! `--max-runtime` skips the models TLC took longer than that to check, by the manifests.
//!
//! A model passes when spock's verdict is TLC's and, for models TLC checked to the end, the
//! distinct and generated counts and the depth are TLC's too.
//!
//! The manifests were recorded with several workers, and TLC's depth is then an estimate
//! (`TLCTrace.getLevel`). With `--tlc tla2tools.jar`, a model whose counts differ from its
//! manifest is checked again by TLC with one worker, whose counts are exact, and spock is
//! compared with those. `--java` names the java to run it with, and `--tla-library` a
//! directory of modules TLC doesn't ship, such as tlapm's `library/` with `TLAPS.tla`.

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
    let mut tlc: Option<Tlc> = None;
    let mut java = PathBuf::from("java");
    let mut library = None;
    let mut options = Options::default();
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
            "--tlc" => {
                tlc = args.next().map(|jar| Tlc {
                    jar: PathBuf::from(jar),
                    java: PathBuf::new(),
                    library: None,
                })
            }
            "--java" => java = args.next().map(PathBuf::from).expect("a path"),
            "--tla-library" => library = args.next().map(PathBuf::from),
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
        tlc.library = library;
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
        let expected_distinct = case.distinct.unwrap_or(1_000_000);
        options.max_distinct = Some(expected_distinct.saturating_mul(2) + 10_000);
        let run = std::panic::catch_unwind(AssertUnwindSafe(|| {
            Model::load_files(&case.module, Some(&case.config)).map(|model| {
                let report = check(&model, &options);
                (report, model.unchecked.clone())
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
            Ok(Ok((report, unchecked))) => match compare(case, &report).or_else(|why| match &tlc {
                Some(tlc) if case.result == "success" && !why.starts_with("error") => {
                    tlc.recheck(case, &report, why)
                }
                _ => Err(why),
            }) {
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

/// TLC, to recheck a model with one worker.
struct Tlc {
    jar: PathBuf,
    java: PathBuf,
    library: Option<PathBuf>,
}

impl Tlc {
    /// Whether spock's counts are the ones TLC reports with one worker.
    fn recheck(&self, case: &Case, report: &Report, why: String) -> Result<(), String> {
        let meta = std::env::temp_dir().join(format!("spock-tlc-{}", std::process::id()));
        let mut command = std::process::Command::new(&self.java);
        if let Some(library) = &self.library {
            command.arg(format!("-DTLA-Library={}", library.display()));
        }
        let output = command
            .arg("-XX:+UseParallelGC")
            .arg("-cp")
            .arg(&self.jar)
            .arg("tlc2.TLC")
            .args(["-workers", "1", "-lncheck", "final", "-cleanup", "-metadir"])
            .arg(&meta)
            .arg("-config")
            .arg(&case.config)
            .arg(&case.module)
            .output()
            .map_err(|err| format!("{why}; running TLC failed: {err}"))?;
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
        let spock = (Some(report.distinct), Some(report.generated), Some(u64::from(report.depth)));
        if tlc == spock { Ok(()) } else { Err(format!("{why}; TLC with one worker: {tlc:?}")) }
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
