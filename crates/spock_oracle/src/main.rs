//! The oracle (RFD0003): runs `spock check --json` on each port in a pairs file and TLC on the
//! TLA+ spec it was ported from, and checks that their answers are equivalent.
//!
//! ```text
//! spock_oracle --examples <tlaplus/Examples checkout> [--pairs specs/pairs.json]
//!     [--spock target/release/spock] [--tlc tla2tools.jar] [--java java]
//!     [--class-path DIR_OR_JAR]... [--workers N] [--filter TEXT] [--tlc-only] [--no-cache]
//! ```
//!
//! TLC's jar and class path default to where tlaplus/Examples' CI puts them, under
//! `~/.cache/spock/tlc-deps`, so the oracle checks the ports against the TLC that checks the
//! Examples.
//!
//! It links no spock crate: spock is a command it runs, like TLC. What TLC prints is cached by
//! the contents of the spec's directory, the config and the jar, in
//! `target/spock-oracle/tlc.json`, since TLC is the slow side.

mod answer;
mod parity;
mod tlc;

use std::{
    path::{Path, PathBuf},
    process::ExitCode,
};

use answer::Answer;
use parity::Verdict;

#[derive(serde::Deserialize, Clone)]
struct Pair {
    spock: String,
    model: String,
    tla: String,
    cfg: String,
    /// Properties of the config that the port doesn't check.
    #[serde(default)]
    unported: Vec<String>,
    /// False when the port leaves out the config's symmetry, which the engine doesn't apply
    /// yet. TLC then runs without it, and both check the whole state graph.
    #[serde(default = "keep")]
    symmetry: bool,
    /// True when the config uses TLA+'s action composition, `\cdot`, which TLC checks only
    /// with an experimental flag that Examples' CI sets for such models.
    #[serde(default)]
    action_composition: bool,
}

fn keep() -> bool {
    true
}

struct Options {
    examples: PathBuf,
    pairs: PathBuf,
    spock: PathBuf,
    tlc: tlc::Tlc,
    workers: usize,
    filter: Option<String>,
    tlc_only: bool,
    cache: Option<PathBuf>,
}

const USAGE: &str = "usage: spock_oracle --examples <tlaplus/Examples checkout> [--pairs specs/pairs.json] \
[--spock target/release/spock] [--tlc tla2tools.jar] [--java java] [--class-path PATH]... [--workers N] \
[--filter TEXT] [--tlc-only] [--no-cache]";

fn main() -> ExitCode {
    let options = match parse_args(std::env::args().skip(1)) {
        Ok(options) => options,
        Err(message) => {
            eprintln!("{message}\n{USAGE}");
            return ExitCode::from(2);
        }
    };
    let pairs: Vec<Pair> = match std::fs::read_to_string(&options.pairs)
        .map_err(|e| e.to_string())
        .and_then(|text| serde_json::from_str(&text).map_err(|e| e.to_string()))
    {
        Ok(pairs) => pairs,
        Err(err) => {
            eprintln!("{}: {err}", options.pairs.display());
            return ExitCode::from(2);
        }
    };
    let mut cache = options.cache.as_deref().map(tlc::Cache::load).unwrap_or_default();
    let mut tally = [0usize; 4];
    let selected: Vec<&Pair> = pairs
        .iter()
        .filter(|p| {
            options
                .filter
                .as_ref()
                .is_none_or(|f| p.spock.contains(f.as_str()) || p.tla.contains(f.as_str()))
        })
        .collect();
    for pair in &selected {
        let label = format!("{} {}", pair.spock, pair.model);
        let model = tlc::Model {
            tla: options.examples.join(&pair.tla),
            cfg: options.examples.join(&pair.cfg),
            symmetry: pair.symmetry,
            action_composition: pair.action_composition,
        };
        let tlc = cache.answer(&options.tlc, &model);
        let how = if pair.symmetry { "" } else { ", without SYMMETRY" };
        if let Some(path) = &options.cache {
            cache.save(path);
        }
        if options.tlc_only {
            println!("TLC  {label}: {}{how}", tlc.describe());
            continue;
        }
        let spock = run_spock(&options, pair);
        let verdict = parity::compare(&spock, &tlc, &pair.unported);
        let (index, word) = match verdict {
            Verdict::Pass(_) => (0, "PASS"),
            Verdict::Partial(_) => (1, "PART"),
            Verdict::Fail(_) => (2, "FAIL"),
            Verdict::Skip(_) => (3, "SKIP"),
        };
        tally[index] += 1;
        println!("{word} {label}: {}", verdict.why());
        println!("       spock: {}", spock.describe());
        println!("       TLC:   {}{how}", tlc.describe());
    }
    if !options.tlc_only {
        println!(
            "{} pairs: {} pass, {} partial, {} fail, {} skipped",
            selected.len(),
            tally[0],
            tally[1],
            tally[2],
            tally[3]
        );
    }
    if tally[2] > 0 { ExitCode::FAILURE } else { ExitCode::SUCCESS }
}

fn parse_args(mut args: impl Iterator<Item = String>) -> Result<Options, String> {
    let mut examples = None;
    let mut pairs = PathBuf::from("specs/pairs.json");
    let mut spock = PathBuf::from("target/release/spock");
    let mut jar = None;
    let mut java = None;
    let mut class_path = Vec::new();
    let mut workers = 4;
    let mut filter = None;
    let mut tlc_only = false;
    let mut cache = Some(PathBuf::from("target/spock-oracle/tlc.json"));
    while let Some(arg) = args.next() {
        let mut value = || args.next().ok_or_else(|| format!("{arg} takes a value"));
        match arg.as_str() {
            "--examples" => examples = Some(PathBuf::from(value()?)),
            "--pairs" => pairs = PathBuf::from(value()?),
            "--spock" => spock = PathBuf::from(value()?),
            "--tlc" => jar = Some(PathBuf::from(value()?)),
            "--java" => java = Some(PathBuf::from(value()?)),
            "--class-path" => class_path.push(PathBuf::from(value()?)),
            "--workers" => {
                workers = value()?.parse().map_err(|_| "--workers takes a number".to_string())?
            }
            "--filter" => filter = Some(value()?),
            "--tlc-only" => tlc_only = true,
            "--no-cache" => cache = None,
            _ => return Err(format!("unknown argument {arg}")),
        }
    }
    let examples = examples.ok_or("--examples names a checkout of tlaplus/Examples")?;
    let jar = jar.or_else(|| home(TLC_JAR)).ok_or(format!(
        "--tlc names tla2tools.jar; the default, ~/{TLC_JAR}, is missing: \
         wget -P ~/.cache/spock/tlc-deps/tools {TLC_ROLLING}"
    ))?;
    let class_path = if class_path.is_empty() { default_class_path()? } else { class_path };
    Ok(Options {
        examples,
        pairs,
        spock,
        tlc: tlc::Tlc { jar, java: java.unwrap_or_else(find_java), class_path },
        workers,
        filter,
        tlc_only,
        cache,
    })
}

/// TLC's default jar, relative to the home directory: the rolling build that tlaplus/Examples'
/// CI downloads, where `bench/` finds it too, so both compare spock with one TLC.
const TLC_JAR: &str = ".cache/spock/tlc-deps/tools/tla2tools.jar";

const TLC_ROLLING: &str =
    "https://github.com/tlaplus/tlaplus/releases/download/rolling/tla2tools.jar";

/// TLC's default class path, relative to the home directory, with the command that fetches
/// each entry: the community modules' jar, whose Java overrides some specs need (YoYoAllGraphs
/// calls UndirectedGraphs' IsStronglyConnected), and tlapm's library, which has `TLAPS`.
const CLASS_PATH: [(&str, &str); 2] = [
    (
        ".cache/spock/tlc-deps/community/modules.jar",
        "curl -L --create-dirs -o ~/.cache/spock/tlc-deps/community/modules.jar \
         https://github.com/tlaplus/CommunityModules/releases/latest/download/CommunityModules-deps.jar",
    ),
    (
        ".cache/spock/tlc-deps/tlapm/library",
        "git clone --depth 1 https://github.com/tlaplus/tlapm ~/.cache/spock/tlc-deps/tlapm",
    ),
];

fn default_class_path() -> Result<Vec<PathBuf>, String> {
    CLASS_PATH
        .iter()
        .map(|(path, fetch)| {
            home(path).ok_or(format!(
                "--class-path adds where TLC finds modules; the default, ~/{path}, is missing: \
                 {fetch}"
            ))
        })
        .collect()
}

fn home(relative: &str) -> Option<PathBuf> {
    let path = PathBuf::from(std::env::var_os("HOME")?).join(relative);
    path.exists().then_some(path)
}

/// `$JAVA_HOME/bin/java`, Homebrew's OpenJDK, or `java` on the path.
fn find_java() -> PathBuf {
    if let Some(home) = std::env::var_os("JAVA_HOME") {
        return Path::new(&home).join("bin/java");
    }
    let brew = Path::new("/opt/homebrew/opt/openjdk/bin/java");
    if brew.exists() { brew.to_path_buf() } else { PathBuf::from("java") }
}

fn run_spock(options: &Options, pair: &Pair) -> Answer {
    let output = std::process::Command::new(&options.spock)
        .arg("check")
        .arg(&pair.spock)
        .args(["--model", &pair.model, "--json", "--workers"])
        .arg(options.workers.to_string())
        .output();
    match output {
        Err(err) => Answer::not_run(format!("running {} failed: {err}", options.spock.display())),
        Ok(output) => answer::from_spock_json(&String::from_utf8_lossy(&output.stdout))
            .unwrap_or_else(|why| {
                let stderr = String::from_utf8_lossy(&output.stderr);
                let last = stderr.lines().last().unwrap_or("").trim();
                Answer::not_run(format!(
                    "no report ({why}){}",
                    if last.is_empty() { String::new() } else { format!(": {last}") }
                ))
            }),
    }
}
