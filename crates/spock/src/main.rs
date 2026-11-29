//! The `spock` command.
//!
//! `spock check X.spock [--model NAME] [--workers N] [--json]` checks a model of a `.spock` file
//! with the compiled engine (RFD0001, RFD0004). `--ir` prints the model's IR instead, for
//! working on the engine.

use std::process::ExitCode;

const USAGE: &str = "usage:
  spock check X.spock [--model NAME] [--workers N] [--json] [--ir]";

/// The exit code for an error in the spec, as TLC's.
const SPEC_ERROR: u8 = 150;

fn main() -> ExitCode {
    let mut args = std::env::args().skip(1);
    match args.next().as_deref() {
        Some("check") => check(args),
        Some("help" | "--help" | "-h") => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        _ => usage(),
    }
}

fn check(mut args: impl Iterator<Item = String>) -> ExitCode {
    let mut spec = None;
    let mut model = None;
    let mut ir = false;
    let mut json = false;
    let mut workers = None::<usize>;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--model" => match args.next() {
                Some(name) => model = Some(name),
                None => return usage(),
            },
            "--workers" => match args.next().and_then(|n| n.parse().ok()) {
                Some(n) => workers = Some(n),
                None => return usage(),
            },
            "--ir" => ir = true,
            "--json" => json = true,
            _ if spec.is_none() && !arg.starts_with("--") => spec = Some(arg),
            _ => return usage(),
        }
    }
    let Some(spec) = spec else { return usage() };
    let source = match std::fs::read_to_string(&spec) {
        Ok(source) => source,
        Err(err) => {
            eprintln!("{spec}: {err}");
            return ExitCode::from(SPEC_ERROR);
        }
    };
    let program = match spock_types::load(&spec, &source, model.as_deref()) {
        Ok(program) => program,
        Err(diagnostic) => {
            eprint!("{}", diagnostic.render(&spec, &source));
            return ExitCode::from(SPEC_ERROR);
        }
    };
    if ir {
        println!("{program:#?}");
        return ExitCode::SUCCESS;
    }
    let _ = (json, workers);
    eprintln!(
        "{spec}: model {} is well typed, but the engine can't check spock_ir yet (RFD0004)",
        program.model.name
    );
    ExitCode::from(2)
}

fn usage() -> ExitCode {
    eprintln!("{USAGE}");
    ExitCode::from(2)
}
