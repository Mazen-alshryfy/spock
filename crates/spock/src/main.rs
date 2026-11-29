//! The `spock` command.
//!
//! - `spock import Spec.tla [--config Spec.cfg]... [--output Spec.spock]` translates a TLA+ spec
//!   and its TLC configs into one `.spock` file (RFD0003).
//! - `spock check X.spock [--model NAME] [--workers N]` checks a model of a `.spock` file, and
//!   exits with TLC's codes (RFD0001). `spock check Spec.tla [--config Spec.cfg]` checks a TLA+
//!   spec directly, during development.
//!
//! The compiled engine (RFD0004) checks the models it supports, and the interpreter the rest;
//! `--engine compiled` or `--engine interp` picks one.

use std::{
    path::{Path, PathBuf},
    process::ExitCode,
};

use spock_check::{Options, check, render};
use spock_eval::{LoadError, Model, import::import};

const USAGE: &str = "usage:
  spock import Spec.tla [--config Spec.cfg]... [--output Spec.spock]
  spock check X.spock [--model NAME] [--workers N] [--engine auto|compiled|interp]
  spock check Spec.tla [--config Spec.cfg] [--workers N] [--engine auto|compiled|interp]";

/// TLC's exit code for an error in the spec or its config.
const SPEC_ERROR: u8 = 150;

/// Which engine checks a model.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Engine {
    /// The compiled engine if it supports the model, else the interpreter.
    Auto,
    Compiled,
    Interp,
}

fn main() -> ExitCode {
    let mut args = std::env::args().skip(1);
    match args.next().as_deref() {
        Some("check") => check_command(args),
        Some("import") => import_command(args),
        Some("help" | "--help" | "-h") => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        _ => usage(),
    }
}

fn check_command(mut args: impl Iterator<Item = String>) -> ExitCode {
    let mut spec = None;
    let mut config = None;
    let mut model = None;
    let mut options = Options { progress: true, ..Options::default() };
    let mut engine = Engine::Auto;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--config" => match args.next() {
                Some(path) => config = Some(PathBuf::from(path)),
                None => return usage(),
            },
            "--engine" => match args.next().as_deref() {
                Some("auto") => engine = Engine::Auto,
                Some("compiled") => engine = Engine::Compiled,
                Some("interp") => engine = Engine::Interp,
                _ => return usage(),
            },
            "--model" => match args.next() {
                Some(name) => model = Some(name),
                None => return usage(),
            },
            "--workers" => match args.next().and_then(|n| n.parse().ok()) {
                Some(n) => options.workers = n,
                None => return usage(),
            },
            _ if spec.is_none() && !arg.starts_with("--") => spec = Some(PathBuf::from(arg)),
            _ => return usage(),
        }
    }
    let Some(spec) = spec else {
        return usage();
    };
    let loaded = if spec.extension().is_some_and(|e| e == "spock") {
        if config.is_some() {
            eprintln!("a .spock file declares its models; choose one with --model");
            return usage();
        }
        Model::load_spock(&spec, model.as_deref())
    } else {
        if model.is_some() {
            eprintln!("--model chooses a model of a .spock file; a .tla spec takes --config");
            return usage();
        }
        Model::load_files(&spec, config.as_deref())
    };
    let model = match loaded {
        Ok(model) => model,
        Err(err) => return load_error(&err),
    };
    let report = match engine {
        Engine::Interp => check(&model, &options),
        Engine::Auto | Engine::Compiled => match spock_engine::check(&model, &options) {
            Ok(report) => report,
            Err(why) if engine == Engine::Auto => {
                eprintln!(
                    "The interpreter checks this model: the compiled engine doesn't support {why}."
                );
                check(&model, &options)
            }
            Err(why) => {
                eprintln!("The compiled engine doesn't support {why}.");
                return ExitCode::from(SPEC_ERROR);
            }
        },
    };
    print!("{}", render(&model, &report));
    ExitCode::from(report.outcome.exit_code() as u8)
}

fn import_command(mut args: impl Iterator<Item = String>) -> ExitCode {
    let mut spec = None;
    let mut configs = Vec::new();
    let mut output = None;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--config" => match args.next() {
                Some(path) => configs.push(PathBuf::from(path)),
                None => return usage(),
            },
            "--output" | "-o" => match args.next() {
                Some(path) => output = Some(PathBuf::from(path)),
                None => return usage(),
            },
            _ if spec.is_none() && !arg.starts_with("--") => spec = Some(PathBuf::from(arg)),
            _ => return usage(),
        }
    }
    let Some(spec) = spec else {
        return usage();
    };
    if configs.is_empty() && spec.with_extension("cfg").exists() {
        configs.push(spec.with_extension("cfg"));
    }
    let modules = match import(&spec, &configs) {
        Ok(modules) => modules,
        Err(err) => return load_error(&err),
    };
    let output = output.unwrap_or_else(|| spec.with_extension("spock"));
    if let Err(err) = std::fs::write(&output, spock_syntax::print_spock(&modules)) {
        eprintln!("{}: {err}", output.display());
        return ExitCode::from(SPEC_ERROR);
    }
    let from: Vec<String> = std::iter::once(&spec).chain(&configs).map(|p| file_name(p)).collect();
    println!("Wrote {}, from {}.", file_name(&output), list(&from));
    ExitCode::SUCCESS
}

fn file_name(path: &Path) -> String {
    path.file_name().map_or_else(|| path.display().to_string(), |n| n.to_string_lossy().into())
}

/// `a`, `a and b`, `a, b and c`.
fn list(items: &[String]) -> String {
    match items {
        [] => String::new(),
        [one] => one.clone(),
        [init @ .., last] => format!("{} and {last}", init.join(", ")),
    }
}

fn load_error(err: &LoadError) -> ExitCode {
    eprintln!("{err}");
    ExitCode::from(SPEC_ERROR)
}

fn usage() -> ExitCode {
    eprintln!("{USAGE}");
    ExitCode::from(2)
}
