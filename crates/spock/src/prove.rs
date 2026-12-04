//! `spock prove` and `spock check --symbolic` (RFD0009).

use std::{path::PathBuf, process::ExitCode, time::Duration};

use spock_ir::Program;
use spock_report::{Sources, json};
use spock_smt::{
    ProveOptions, ProveOutcome, Solver, SymbolicOptions, SymbolicOutcome, TriageOptions,
    check_symbolic, prove, triage_failure_ctis,
};

use crate::{SPEC_ERROR, in_color, load_abstract, span_location};

/// Which external SMT solver to run.
#[derive(Clone, Copy, Default, clap::ValueEnum)]
pub enum SolverArg {
    #[default]
    Z3,
    Cvc5,
}

impl From<SolverArg> for Solver {
    fn from(arg: SolverArg) -> Self {
        match arg {
            SolverArg::Z3 => Solver::Z3,
            SolverArg::Cvc5 => Solver::Cvc5,
        }
    }
}

#[derive(clap::Args)]
pub struct ProveArgs {
    /// The `.spock` file.
    pub spec: String,
    /// The model to prove, which a file with one model needn't name.
    #[arg(long, value_name = "NAME")]
    pub model: Option<String>,
    /// SMT solver to use (`z3` or `cvc5`).
    #[arg(long, value_enum, default_value_t = SolverArg::Z3)]
    pub solver: SolverArg,
    /// Per-obligation solver timeout in seconds.
    #[arg(long, value_name = "SECS", default_value_t = 10)]
    pub timeout: u64,
    /// Run up to N solver obligations in parallel [default: one per core].
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u64).range(1..))]
    pub workers: Option<u64>,
    /// Skip checking that `assumptions` are satisfiable.
    #[arg(long)]
    pub no_vacuity: bool,
    /// Print the SMT-LIB2 transcript for failed or unknown obligations.
    #[arg(long)]
    pub dump_smt: bool,
    /// Ignore the proof cache and do not write to it.
    #[arg(long)]
    pub no_cache: bool,
    /// Store proof cache entries in DIR instead of the default cache location.
    #[arg(long, value_name = "DIR")]
    pub cache_dir: Option<PathBuf>,
    /// Bounded reachability depth for triaging CTIs (0 disables triage).
    #[arg(long, value_name = "N", default_value_t = 6)]
    pub triage_depth: usize,
    /// Print the proof report as JSON.
    #[arg(long)]
    pub json: bool,
}

pub fn run(args: ProveArgs) -> ExitCode {
    let spec = args.spec.as_str();
    let (source, program) = match load_abstract(spec, args.model.as_deref()) {
        Ok(loaded) => loaded,
        Err(not) => {
            if args.json {
                let out =
                    json::prove_error(spec, args.model.as_deref(), &not.message, not.location);
                println!("{out}");
            }
            eprint!("{}", not.text);
            return ExitCode::from(SPEC_ERROR);
        }
    };
    let options = ProveOptions {
        solver: args.solver.into(),
        timeout: Duration::from_secs(args.timeout),
        workers: args.workers.map_or(0, |n| n as usize),
        check_vacuity: !args.no_vacuity,
        dump_smt: args.dump_smt,
        no_cache: args.no_cache,
        cache_dir: args.cache_dir,
    };
    let report = prove(&program, &options);
    let triage = if args.triage_depth > 0 && matches!(report.outcome, ProveOutcome::Failed { .. }) {
        let opts = TriageOptions {
            solver: args.solver.into(),
            max_depth: args.triage_depth,
            timeout: Duration::from_secs(args.timeout.clamp(1, 2)),
        };
        triage_failure_ctis(&program, &report, &opts)
    } else {
        Vec::new()
    };
    let color = in_color(&std::io::stdout());
    let sources =
        Sources { spec, source: &source, program: &program, files: &spock_report::Disk, color };
    if args.json {
        let location = match &report.outcome {
            ProveOutcome::Error { span: Some(span), .. } => span_location(&sources, *span),
            _ => None,
        };
        println!("{}", json::prove_report(spec, &program, &report, &triage, location));
    } else {
        print!("{}", spock_report::prove_with_triage(&sources, &report, &triage));
    }
    ExitCode::from(u8::try_from(report.outcome.exit_code()).unwrap_or(SPEC_ERROR))
}

pub fn run_symbolic(
    spec: &str,
    source: &str,
    program: &Program,
    options: SymbolicOptions,
    as_json: bool,
) -> ExitCode {
    let report = check_symbolic(program, &options);
    let color = in_color(&std::io::stdout());
    let sources = Sources { spec, source, program, files: &spock_report::Disk, color };
    if as_json {
        let location = match &report.outcome {
            SymbolicOutcome::Error { span: Some(span), .. } => span_location(&sources, *span),
            _ => None,
        };
        println!("{}", json::symbolic_report(spec, program, &report, location));
    } else {
        print!("{}", spock_report::symbolic(&sources, &report));
    }
    let code = match &report.outcome {
        SymbolicOutcome::Ok => 0,
        SymbolicOutcome::AssumptionViolated { .. } => 10,
        SymbolicOutcome::InvariantViolated { .. } => 12,
        SymbolicOutcome::PropertyViolated { .. } => 13,
        SymbolicOutcome::Unknown { .. } => 15,
        SymbolicOutcome::Error { .. } => SPEC_ERROR,
    };
    ExitCode::from(code)
}
