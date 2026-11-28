//! The `spock` command.
//!
//! `spock check Spec.tla [--config Spec.cfg] [--workers N]` checks a TLA+ spec with its TLC
//! config, and exits with TLC's codes (RFD0001). It will read `.spock` files once RFD0003's
//! parser exists, and `spock import` will write them.

use std::{path::PathBuf, process::ExitCode};

use spock_check::{Options, check, render};
use spock_eval::Model;

const USAGE: &str = "usage: spock check Spec.tla [--config Spec.cfg] [--workers N]";

fn main() -> ExitCode {
    let mut args = std::env::args().skip(1);
    match args.next().as_deref() {
        Some("check") => check_command(args),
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
    let mut options = Options { progress: true, ..Options::default() };
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--config" => match args.next() {
                Some(path) => config = Some(PathBuf::from(path)),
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
    let model = match Model::load_files(&spec, config.as_deref()) {
        Ok(model) => model,
        Err(err) => {
            eprintln!("{err}");
            return ExitCode::from(150);
        }
    };
    let report = check(&model, &options);
    print!("{}", render(&model, &report));
    ExitCode::from(report.outcome.exit_code() as u8)
}

fn usage() -> ExitCode {
    eprintln!("{USAGE}");
    ExitCode::from(2)
}
