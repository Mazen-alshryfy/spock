//! `spock trace`: a trace of a system's run, checked against a model (RFD0008), and what the
//! check found, for people or as RFD0003's JSON report.

use std::{collections::BTreeSet, io::Read as _, process::ExitCode};

use spock_engine::trace::{Matched, Options, Outcome};
use spock_ir::{Program, Seen, Trace, Ty, Type, TypeDefKind};
use spock_report::{Sources, TraceFile, json, json::TraceCoverage};

use crate::{SPEC_ERROR, in_color, load, location};

/// The exit code for a trace that no behavior of the model matches.
const DIVERGES: u8 = 14;
/// The exit code for a trace that conforms to the model but fails a coverage gate.
const COVERAGE: u8 = 16;

#[derive(clap::Args)]
pub struct TraceArgs {
    /// The `.spock` file.
    spec: String,
    /// The trace: JSON lines, a behavior as `spock check` prints one, or `-` for stdin.
    trace: String,
    /// The model to check the trace against, which a file with one model needn't name.
    #[arg(long, value_name = "NAME")]
    model: Option<String>,
    /// Stop with an error when the run could be in more than N states at one of the trace's
    /// [default: 1000000].
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u64).range(1..))]
    max_states: Option<u64>,
    /// Fail unless every leaf action reachable from `next` is exercised by the trace.
    #[arg(long)]
    require_all_actions: bool,
    /// Require specific action names (`State::foo` or `foo`, comma-separated or repeatable).
    #[arg(long, value_name = "ACTION", value_delimiter = ',')]
    require_actions: Vec<String>,
    /// Fail unless every `State` field is observed at least once in the trace.
    #[arg(long)]
    require_all_fields: bool,
    /// Require specific `State` field names (comma-separated or repeatable).
    #[arg(long, value_name = "FIELD", value_delimiter = ',')]
    require_fields: Vec<String>,
    /// Fail if pure-stutter observations exceed N.
    #[arg(long, value_name = "N")]
    max_stutters: Option<usize>,
    /// Print the report as JSON (RFD0003).
    #[arg(long)]
    json: bool,
}

pub fn run(args: TraceArgs) -> ExitCode {
    let spec = args.spec.as_str();
    let model = args.model.as_deref();
    let from_stdin = args.trace == "-";
    let path = if from_stdin { "<stdin>" } else { args.trace.as_str() };
    let cannot = |message: &str, location: Option<json::Location>, text: &str| {
        if args.json {
            println!("{}", json::trace_error(spec, model, path, message, location));
        }
        eprint!("{text}");
        ExitCode::from(SPEC_ERROR)
    };
    let (source, program) = match load(spec, model) {
        Ok(loaded) => loaded,
        Err(not) => return cannot(&not.message, not.location, &not.text),
    };
    let text = if from_stdin {
        let mut buf = String::new();
        match std::io::stdin().read_to_string(&mut buf) {
            Ok(_) => buf,
            Err(err) => return cannot(&err.to_string(), None, &format!("{path}: {err}\n")),
        }
    } else {
        match std::fs::read_to_string(path) {
            Ok(text) => text,
            Err(err) => return cannot(&err.to_string(), None, &format!("{path}: {err}\n")),
        }
    };
    let trace = match spock_types::trace(&program, path, &text) {
        Ok(trace) => trace,
        Err(diagnostics) => {
            let out =
                spock_report::diagnostics(&diagnostics, path, &text, in_color(&std::io::stderr()));
            let first = &diagnostics[0];
            return cannot(&first.message, Some(location(path, &text, first.span)), &out);
        }
    };
    let defaults = Options::default();
    let options =
        Options { max_states: args.max_states.map_or(defaults.max_states, |n| n as usize) };
    let report = spock_engine::validate(&program, &trace, &options);
    let coverage = match &report.outcome {
        Outcome::Matches { behavior } => Some(compute_coverage(&program, &trace, behavior)),
        _ => None,
    };
    let coverage_errors =
        coverage.as_ref().map_or_else(Vec::new, |cov| check_coverage_gates(cov, &args));
    let color = in_color(&std::io::stdout());
    let sources = Sources { spec, source: &source, program: &program, color };
    let file = TraceFile { path, text: &text, trace: &trace };
    if args.json {
        let location = match &report.outcome {
            Outcome::Error { span: Some(span), .. } => crate::span_location(&sources, *span),
            Outcome::Error { span: None, at: Some(at), .. } => {
                Some(location(path, &text, file.line_span(*at)))
            }
            _ => None,
        };
        let lines: Vec<u32> = trace.events.iter().map(|e| e.line).collect();
        println!(
            "{}",
            json::trace_report(
                spec,
                path,
                &program,
                &lines,
                &report,
                location,
                coverage.as_ref(),
                &coverage_errors,
            )
        );
    } else {
        print!("{}", spock_report::trace(&sources, &file, &report));
        if !coverage_errors.is_empty() {
            println!("error: trace coverage failed:");
            for err in &coverage_errors {
                println!("  {err}");
            }
        }
    }
    ExitCode::from(match report.outcome {
        Outcome::Matches { .. } if !coverage_errors.is_empty() => COVERAGE,
        Outcome::Matches { .. } => 0,
        Outcome::InvariantViolated { .. } => 12,
        Outcome::PropertyViolated { .. } => 13,
        Outcome::Diverges { .. } => DIVERGES,
        Outcome::Error { .. } => SPEC_ERROR,
    })
}

fn compute_coverage(program: &Program, trace: &Trace, behavior: &[Matched]) -> TraceCoverage {
    let mut actions = BTreeSet::new();
    let mut stutters = 0usize;
    for (idx, step) in behavior.iter().enumerate() {
        if let Some(id) = step.state.action {
            actions.insert(program.actions[id.index()].name.clone());
        } else if idx > 0 {
            stutters += 1;
        }
    }
    let leaf_actions = spock_engine::trace::step_actions(program);
    let missing_actions = leaf_actions.iter().filter(|a| !actions.contains(*a)).cloned().collect();
    let spec_fields = state_field_paths(program);
    let mut observed = BTreeSet::new();
    let state_ty = program.tys.iter().position(|t| *t == Type::Def(program.state));
    if let Some(ty_idx) = state_ty {
        let state_ty = Ty(ty_idx as u32);
        for ev in &trace.events {
            collect_observed_paths(program, state_ty, "", &ev.state, &mut observed);
        }
    }
    let missing_fields = spec_fields.iter().filter(|f| !observed.contains(*f)).cloned().collect();
    TraceCoverage {
        actions: actions.into_iter().collect(),
        leaf_actions,
        missing_actions,
        observed_fields: observed.into_iter().collect(),
        spec_fields,
        missing_fields,
        stutters,
    }
}

/// Lists every leaf field path on `State`, expanding nested structs as `p.a`, `p.b`
/// (while keeping empty structs and non-struct fields as a single entry).
fn state_field_paths(program: &Program) -> Vec<String> {
    fn walk(program: &Program, ty: Ty, prefix: &str, out: &mut Vec<String>) {
        if let Type::Def(id) = program.ty(ty)
            && let TypeDefKind::Struct(fields) = &program.def(*id).kind
            && !fields.is_empty()
        {
            for f in fields {
                let path =
                    if prefix.is_empty() { f.name.clone() } else { format!("{prefix}.{}", f.name) };
                walk(program, f.ty, &path, out);
            }
            return;
        }
        if !prefix.is_empty() {
            out.push(prefix.to_owned());
        }
    }
    let mut out = Vec::new();
    if let TypeDefKind::Struct(fields) = &program.def(program.state).kind {
        for f in fields {
            walk(program, f.ty, &f.name, &mut out);
        }
    }
    out
}

fn seen_has_observation(seen: &Seen) -> bool {
    match seen {
        Seen::Unknown => false,
        Seen::Is(_) => true,
        Seen::Fields(parts) => parts.iter().any(seen_has_observation),
        Seen::Keys(entries) => entries.iter().any(|(_, v)| seen_has_observation(v)),
        Seen::Items(items) => items.iter().any(|(_, v)| seen_has_observation(v)),
    }
}

fn collect_observed_paths(
    program: &Program,
    ty: Ty,
    prefix: &str,
    seen: &Seen,
    out: &mut BTreeSet<String>,
) {
    match seen {
        Seen::Unknown => {}
        Seen::Is(_) => {
            if let Type::Def(id) = program.ty(ty)
                && let TypeDefKind::Struct(fields) = &program.def(*id).kind
                && !fields.is_empty()
            {
                for f in fields {
                    let path = if prefix.is_empty() {
                        f.name.clone()
                    } else {
                        format!("{prefix}.{}", f.name)
                    };
                    collect_observed_paths(program, f.ty, &path, seen, out);
                }
            } else if !prefix.is_empty() {
                out.insert(prefix.to_owned());
            }
        }
        Seen::Fields(parts) => {
            if let Type::Def(id) = program.ty(ty)
                && let TypeDefKind::Struct(fields) = &program.def(*id).kind
                && !fields.is_empty()
            {
                for (f, part) in fields.iter().zip(parts) {
                    let path = if prefix.is_empty() {
                        f.name.clone()
                    } else {
                        format!("{prefix}.{}", f.name)
                    };
                    collect_observed_paths(program, f.ty, &path, part, out);
                }
            } else if !prefix.is_empty() && seen_has_observation(seen) {
                out.insert(prefix.to_owned());
            }
        }
        Seen::Keys(_) | Seen::Items(_) => {
            if !prefix.is_empty() && seen_has_observation(seen) {
                out.insert(prefix.to_owned());
            }
        }
    }
}

fn field_is_observed(cov: &TraceCoverage, wanted: &str) -> bool {
    if cov.observed_fields.iter().any(|f| f == wanted) {
        return true;
    }
    // A struct field name like `p` is satisfied when all of its expanded leaf paths (`p.*`)
    // are observed.
    let prefix = format!("{wanted}.");
    let matching: Vec<&String> =
        cov.spec_fields.iter().filter(|f| f.starts_with(&prefix)).collect();
    !matching.is_empty()
        && matching.iter().all(|leaf| cov.observed_fields.iter().any(|obs| obs == *leaf))
}

fn action_matches(observed: &[String], req: &str) -> bool {
    if observed.iter().any(|name| name == req) {
        return true;
    }
    let suffix = format!("::{req}");
    observed.iter().any(|name| name.ends_with(&suffix))
}

fn check_coverage_gates(cov: &TraceCoverage, args: &TraceArgs) -> Vec<String> {
    let mut errors = Vec::new();
    let mut missing_actions = Vec::new();
    if args.require_all_actions {
        for a in &cov.missing_actions {
            if !missing_actions.contains(a) {
                missing_actions.push(a.clone());
            }
        }
    }
    for wanted in &args.require_actions {
        if !action_matches(&cov.actions, wanted) && !missing_actions.contains(wanted) {
            missing_actions.push(wanted.clone());
        }
    }
    if !missing_actions.is_empty() {
        let covered = cov.leaf_actions.len().saturating_sub(cov.missing_actions.len());
        errors.push(format!(
            "actions covered {covered}/{}: missing {}",
            cov.leaf_actions.len(),
            missing_actions.join(", ")
        ));
    }

    let mut missing_fields = Vec::new();
    if args.require_all_fields {
        for f in &cov.missing_fields {
            if !missing_fields.contains(f) {
                missing_fields.push(f.clone());
            }
        }
    }
    for wanted in &args.require_fields {
        if !field_is_observed(cov, wanted) && !missing_fields.contains(wanted) {
            missing_fields.push(wanted.clone());
        }
    }
    if !missing_fields.is_empty() {
        let covered = cov.spec_fields.len().saturating_sub(cov.missing_fields.len());
        errors.push(format!(
            "state fields observed {covered}/{}: never observed {}",
            cov.spec_fields.len(),
            missing_fields.join(", ")
        ));
    }

    if let Some(max) = args.max_stutters
        && cov.stutters > max
    {
        errors.push(format!("stutters {} exceeded --max-stutters {max}", cov.stutters));
    }
    errors
}
