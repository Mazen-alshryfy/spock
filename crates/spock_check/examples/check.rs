//! Checks a TLA+ spec with its TLC config. A development tool: `spock check` reads `.spock`
//! files, which `spock import` will write (RFD0001).
//!
//! cargo gc run --release -p spock_check --example check -- Spec.tla [--config Spec.cfg] [--workers N]

use std::{path::PathBuf, process::ExitCode};

use spock_check::{Options, check, render};
use spock_eval::Model;

fn main() -> ExitCode {
    let mut args = std::env::args().skip(1);
    let mut spec = None;
    let mut config = None;
    let mut options = Options { progress: true, ..Options::default() };
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--config" => config = args.next().map(PathBuf::from),
            "--workers" => match args.next().and_then(|n| n.parse().ok()) {
                Some(n) => options.workers = n,
                None => return usage(),
            },
            _ if spec.is_none() => spec = Some(PathBuf::from(arg)),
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
    eprintln!("usage: check Spec.tla [--config Spec.cfg] [--workers N]");
    ExitCode::from(2)
}
