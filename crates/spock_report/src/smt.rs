//! Reports for `spock prove` and `spock check --symbolic` (RFD0009).

use std::fmt::Write as _;

use spock_engine::State;
use spock_ir::{Program, Temporal};
use spock_smt::{
    DecodedState, Failure, ObligationKind, ProveOutcome, ProveReport, SymbolicOutcome,
    SymbolicReport,
};

use crate::{Sources, quote, show, states};

fn as_state(s: &DecodedState) -> State {
    State { action: s.action, args: s.args.clone(), fields: s.fields.clone() }
}

/// Formats a failed obligation's positive label (`"A preserves B"`, `"A establishes B"`, ...)
/// as a clear failure message (`"A doesn't preserve B"`, `"A doesn't establish B"`, ...).
fn failure_headline(f: &Failure) -> String {
    if f.kind == ObligationKind::Vacuity {
        return f.label.clone();
    }
    for (pos, neg) in [
        (" preserves ", " doesn't preserve "),
        (" establishes ", " doesn't establish "),
        (" satisfies ", " doesn't satisfy "),
        (" implies ", " doesn't imply "),
    ] {
        if let Some((lhs, rhs)) = f.label.split_once(pos) {
            return format!("{lhs}{neg}{rhs}");
        }
    }
    f.label.clone()
}

/// Properties and checks of `program` that `spock prove` and `spock check --symbolic` do not
/// check (deadlock freedom and any temporal property not fully covered by SMT safety extraction).
pub fn smt_unchecked(program: &Program) -> Vec<String> {
    let mut out = Vec::new();
    if program.model.deadlock {
        out.push("deadlock".to_owned());
    }
    for prop in &program.model.properties {
        if !temporal_is_smt_safety(&prop.formula) {
            out.push(prop.name.clone());
        }
    }
    out
}

fn temporal_is_smt_safety(t: &Temporal) -> bool {
    match t {
        Temporal::And(xs) => xs.iter().all(temporal_is_smt_safety),
        Temporal::All(_, _, inner) => temporal_is_smt_safety(inner),
        Temporal::State(_, _) => true,
        Temporal::Always(inner) => {
            matches!(inner.as_ref(), Temporal::State(_, _) | Temporal::Step(_, _))
        }
        Temporal::Not(inner) => matches!(
            inner.as_ref(),
            Temporal::Eventually(ev) if matches!(ev.as_ref(), Temporal::State(_, _))
        ),
        _ => false,
    }
}

/// The report of an inductive proof, as `spock prove` prints it.
pub fn prove(sources: &Sources, report: &ProveReport) -> String {
    let program = sources.program;
    let model = &program.model.name;
    let mut out = String::new();
    match &report.outcome {
        ProveOutcome::Proved => {}
        ProveOutcome::Failed { failures } => {
            for f in failures {
                let target = f.target.split_once('#').map_or(f.target.as_str(), |(base, _)| base);
                let span = match f.kind {
                    ObligationKind::Vacuity => None,
                    _ => sources.function(target),
                };
                out += &sources.error(failure_headline(f), span);
                match (&f.cti.pre, &f.cti.post) {
                    (Some(pre), Some(post)) => {
                        out += "counterexample to induction:\n";
                        out += &show::cti(program, &as_state(pre), Some(&as_state(post)));
                    }
                    (Some(pre), None) => {
                        out += "counterexample state:\n";
                        out += &show::cti(program, &as_state(pre), None);
                    }
                    (None, Some(post)) => {
                        let one = [as_state(post)];
                        out += "counterexample initial state:\n";
                        out += &show::trace(program, &one);
                    }
                    (None, None) => {}
                }
                if let Some(smt) = &f.smt {
                    let _ = writeln!(out, "--- smt-lib2 ---\n{smt}");
                }
            }
        }
        ProveOutcome::Unknown { unknowns } => {
            for u in unknowns {
                let _ =
                    writeln!(out, "warning: solver returned unknown for {}: {}", u.label, u.reason);
                if let Some(smt) = &u.smt {
                    let _ = writeln!(out, "--- smt-lib2 ---\n{smt}");
                }
            }
        }
        ProveOutcome::Error { message, span } => {
            out += &sources.error(message.clone(), *span);
        }
    }
    let elapsed = show::seconds(report.elapsed);
    let unchecked = smt_unchecked(program);
    match &report.outcome {
        ProveOutcome::Proved if report.obligations == 0 && !unchecked.is_empty() => {
            let _ = writeln!(out, "{model}: nothing to prove (0 obligations in {elapsed})");
        }
        ProveOutcome::Proved => {
            let _ = writeln!(
                out,
                "{model}: proved {}/{} obligations in {elapsed} 🖖",
                report.proved, report.obligations
            );
        }
        ProveOutcome::Failed { .. } => {
            let _ = writeln!(
                out,
                "{model}: failed ({}/{} proved, {} failed in {elapsed})",
                report.proved, report.obligations, report.failed
            );
        }
        ProveOutcome::Unknown { .. } => {
            let _ = writeln!(
                out,
                "{model}: unknown ({}/{} proved, {} unknown in {elapsed})",
                report.proved, report.obligations, report.unknown
            );
        }
        ProveOutcome::Error { .. } => {
            let _ = writeln!(out, "{model}: error in {elapsed}");
        }
    }
    if !unchecked.is_empty() && !matches!(report.outcome, ProveOutcome::Error { .. }) {
        let _ = writeln!(out, "warning: not checked by `spock prove`: {}", unchecked.join(", "));
    }
    if let Some(q) = quote::for_prove(model, &report.outcome) {
        out += &q;
    }
    out
}

/// The report of a bounded symbolic check, as `spock check --symbolic` prints it.
pub fn symbolic(sources: &Sources, report: &SymbolicReport) -> String {
    let program = sources.program;
    let model = &program.model.name;
    let behavior = |what: &str, trace: &[DecodedState]| {
        let converted: Vec<State> = trace.iter().map(as_state).collect();
        format!("{what}, {}:\n{}", states(converted.len()), show::trace(program, &converted))
    };
    let mut out = match &report.outcome {
        SymbolicOutcome::Ok => String::new(),
        SymbolicOutcome::AssumptionViolated { name } => {
            sources.error(format!("assumption {name} is false"), sources.function(name))
        }
        SymbolicOutcome::InvariantViolated { name, trace } => {
            sources.error(format!("invariant {name} is violated"), sources.function(name))
                + &behavior("a shortest behavior to a state that violates it", trace)
        }
        SymbolicOutcome::PropertyViolated { name, trace } => {
            sources.error(format!("step property {name} is violated"), sources.function(name))
                + &behavior("a shortest behavior whose last step violates it", trace)
        }
        SymbolicOutcome::Unknown { depth, reason } => {
            sources.error(format!("solver returned unknown at depth {depth}: {reason}"), None)
        }
        SymbolicOutcome::Error { message, span } => sources.error(message.clone(), *span),
    };
    if let Some(smt) = &report.smt {
        let _ = writeln!(out, "--- smt-lib2 ---\n{smt}");
    }
    let elapsed = show::seconds(report.elapsed);
    if matches!(report.outcome, SymbolicOutcome::Ok) {
        let _ = writeln!(
            out,
            "{model}: ok, symbolic up to depth {} in {elapsed} 🖖",
            report.depth_checked
        );
    } else {
        let _ = writeln!(out, "{model}: symbolic, depth {} in {elapsed}", report.depth_checked);
    }
    let unchecked = smt_unchecked(program);
    if !unchecked.is_empty() && !matches!(report.outcome, SymbolicOutcome::Error { .. }) {
        let _ = writeln!(
            out,
            "warning: not checked by `spock check --symbolic`: {}",
            unchecked.join(", ")
        );
    }
    if let Some(q) = quote::for_symbolic(model, &report.outcome) {
        out += &q;
    }
    out
}
