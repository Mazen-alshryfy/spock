//! The `spock` command.
//!
//! `spock check X.spock [--model NAME] [--workers N] [--json]` will check a model of a `.spock`
//! file with the compiled engine (RFD0001, RFD0004). Spock reads no TLA+: the language front end
//! and the engine are being rebuilt on `spock_ir`, so for now the command only says so.

use std::process::ExitCode;

const USAGE: &str = "usage:
  spock check X.spock [--model NAME] [--workers N] [--json]";

fn main() -> ExitCode {
    let mut args = std::env::args().skip(1);
    match args.next().as_deref() {
        Some("check") => {
            eprintln!(
                "spock can't check models yet: the .spock front end and the engine are being rebuilt (RFD0001)"
            );
            ExitCode::from(2)
        }
        Some("help" | "--help" | "-h") => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        _ => {
            eprintln!("{USAGE}");
            ExitCode::from(2)
        }
    }
}
