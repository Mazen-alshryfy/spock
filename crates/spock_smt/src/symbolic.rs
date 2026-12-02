//! Bounded symbolic model checking via SMT (RFD0009, Slice 2 — Apalache's niche).
//!
//! Unrolls `Init(s_0) /\ Next(s_0, s_1) /\ ... /\ Next(s_{k-1}, s_k)` incrementally in Z3
//! (or cvc5), checking types, invariants, initial properties, and step properties at every
//! depth `0..=depth` so any violation found is guaranteed to be a shortest counterexample.

use std::{
    fmt::Write as _,
    time::{Duration, Instant},
};

use serde::{Deserialize, Serialize};
use spock_ir::{Program, Span};

use crate::{
    decode::{DecodedState, decode_int, decode_state},
    encode::{Branch, Encoded, NamedPred, encode, smt_and, smt_or},
    prove::replace_ident,
    solver::{CheckSat, Session, Solver},
};

type ArgBinding = (String, spock_ir::Ty, String);
type StepBranchArgs = Vec<Vec<ArgBinding>>;

/// Options for [`check_symbolic`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SymbolicOptions {
    pub solver: Solver,
    /// Maximum number of steps to unroll (depth 0 checks initial states only).
    pub depth: usize,
    /// Per-check-sat timeout.
    pub timeout: Duration,
    /// Record SMT-LIB2 transcript.
    pub dump_smt: bool,
}

impl Default for SymbolicOptions {
    fn default() -> Self {
        SymbolicOptions {
            solver: Solver::Z3,
            depth: 10,
            timeout: Duration::from_secs(30),
            dump_smt: false,
        }
    }
}

/// Outcome of [`check_symbolic`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SymbolicOutcome {
    /// No safety violation exists within `depth` steps.
    Ok,
    /// An assumption does not hold.
    AssumptionViolated { name: String },
    /// An invariant or state type is violated at `trace.last()`.
    InvariantViolated { name: String, trace: Vec<DecodedState> },
    /// An initial property or step property is violated at `trace.last()`.
    PropertyViolated { name: String, trace: Vec<DecodedState> },
    /// Solver returned `unknown` or timed out at step `depth`.
    Unknown { depth: usize, reason: String },
    /// Encoding or solver error.
    Error { message: String, span: Option<Span> },
}

/// Report of [`check_symbolic`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SymbolicReport {
    /// Highest step depth completely checked without violation.
    pub depth_checked: usize,
    pub elapsed: Duration,
    pub outcome: SymbolicOutcome,
    pub smt: Option<String>,
}

/// Runs bounded symbolic model checking on `program` up to `options.depth` steps.
pub fn check_symbolic(program: &Program, options: &SymbolicOptions) -> SymbolicReport {
    let started = Instant::now();
    let enc = match encode(program) {
        Ok(e) => e,
        Err(err) => {
            return SymbolicReport {
                depth_checked: 0,
                elapsed: started.elapsed(),
                outcome: SymbolicOutcome::Error { message: err.message, span: err.span },
                smt: None,
            };
        }
    };
    let mut session = match Session::start(options.solver, options.timeout, options.dump_smt) {
        Ok(s) => s,
        Err(message) => {
            return SymbolicReport {
                depth_checked: 0,
                elapsed: started.elapsed(),
                outcome: SymbolicOutcome::Error { message, span: None },
                smt: None,
            };
        }
    };

    let finish =
        |depth_checked: usize, outcome: SymbolicOutcome, session: &Session| SymbolicReport {
            depth_checked,
            elapsed: started.elapsed(),
            outcome,
            smt: session.transcript().map(str::to_owned),
        };

    if let Err(message) = session.send(&enc.preamble) {
        return finish(0, SymbolicOutcome::Error { message, span: None }, &session);
    }

    // Check each assumption first.
    for (name, smt) in &enc.assumptions {
        if let Err(message) = session.push() {
            return finish(0, SymbolicOutcome::Error { message, span: None }, &session);
        }
        if let Err(message) = session.send(&format!("(assert (not {smt}))\n")) {
            return finish(0, SymbolicOutcome::Error { message, span: None }, &session);
        }
        match session.check_sat() {
            Ok(CheckSat::Unsat) => {
                let _ = session.pop();
                if let Err(message) = session.send(&format!("(assert {smt})\n")) {
                    return finish(0, SymbolicOutcome::Error { message, span: None }, &session);
                }
            }
            Ok(CheckSat::Sat) => {
                let _ = session.pop();
                return finish(
                    0,
                    SymbolicOutcome::AssumptionViolated { name: name.clone() },
                    &session,
                );
            }
            Ok(CheckSat::Unknown(reason)) => {
                let _ = session.pop();
                return finish(0, SymbolicOutcome::Unknown { depth: 0, reason }, &session);
            }
            Err(message) => {
                return finish(0, SymbolicOutcome::Error { message, span: None }, &session);
            }
        }
    }

    // If `init` has no branches, no state is reachable.
    if enc.init_branches.is_empty() {
        return finish(options.depth, SymbolicOutcome::Ok, &session);
    }

    let state_ty =
        enc.program.tys.iter().position(|t| *t == spock_ir::Type::Def(enc.program.state)).unwrap();

    // Unroll step 0 (`s_0` from `init`).
    let init_step_skolems = match assert_step(&enc, &mut session, &enc.init_branches, None, 0) {
        Ok(sk) => sk,
        Err(message) => return finish(0, SymbolicOutcome::Error { message, span: None }, &session),
    };
    let mut step_branch_args: Vec<StepBranchArgs> = vec![init_step_skolems];

    // Check depth 0 (State types, invariants, initial_props).
    match check_depth(&enc, &mut session, state_ty, 0, &step_branch_args, true) {
        Ok(None) => {}
        Ok(Some(outcome)) => return finish(0, outcome, &session),
        Err(message) => return finish(0, SymbolicOutcome::Error { message, span: None }, &session),
    }

    // Enforce state constraints on `s_0` before exploring successors (matches `spock_engine`).
    if let Err(message) = assert_state_constraints(&enc, &mut session, 0) {
        return finish(0, SymbolicOutcome::Error { message, span: None }, &session);
    }

    // Unroll steps 1..=depth.
    for d in 1..=options.depth {
        if enc.next_branches.is_empty() {
            return finish(options.depth, SymbolicOutcome::Ok, &session);
        }
        let prev = format!("s_{}", d - 1);
        let args = match assert_step(&enc, &mut session, &enc.next_branches, Some(&prev), d) {
            Ok(sk) => sk,
            Err(message) => {
                return finish(d - 1, SymbolicOutcome::Error { message, span: None }, &session);
            }
        };
        step_branch_args.push(args);

        match check_depth(&enc, &mut session, state_ty, d, &step_branch_args, false) {
            Ok(None) => {}
            Ok(Some(outcome)) => return finish(d, outcome, &session),
            Err(message) => {
                return finish(d - 1, SymbolicOutcome::Error { message, span: None }, &session);
            }
        }

        // Enforce state & step constraints on `(s_{d-1}, s_d)` before exploring depth `d + 1`.
        if let Err(message) = assert_state_constraints(&enc, &mut session, d) {
            return finish(d, SymbolicOutcome::Error { message, span: None }, &session);
        }
        if let Err(message) = assert_step_constraints(&enc, &mut session, d) {
            return finish(d, SymbolicOutcome::Error { message, span: None }, &session);
        }
    }

    finish(options.depth, SymbolicOutcome::Ok, &session)
}

fn assert_state_constraints(
    enc: &Encoded<'_>,
    session: &mut Session,
    d: usize,
) -> Result<(), String> {
    if enc.constraints.is_empty() {
        return Ok(());
    }
    let s_d = format!("s_{d}");
    let mut cmd = String::new();
    for (ci, c) in enc.constraints.iter().enumerate() {
        let mut smt = replace_ident(&c.smt, "s_cur", &s_d);
        for sk in &c.skolems {
            let sk_d = format!("{}_c{d}_{ci}", sk.name);
            sk.declare_as(&sk_d, &mut cmd);
            smt = replace_ident(&smt, &sk.name, &sk_d);
        }
        for ax in &c.axioms {
            let mut a = replace_ident(ax, "s_cur", &s_d);
            for sk in &c.skolems {
                a = replace_ident(&a, &sk.name, &format!("{}_c{d}_{ci}", sk.name));
            }
            writeln!(cmd, "(assert {a})").unwrap();
        }
        writeln!(cmd, "(assert {smt})").unwrap();
    }
    session.send(&cmd)
}

fn assert_step_constraints(
    enc: &Encoded<'_>,
    session: &mut Session,
    d: usize,
) -> Result<(), String> {
    if enc.step_constraints.is_empty() {
        return Ok(());
    }
    let s_prev = format!("s_{}", d - 1);
    let s_d = format!("s_{d}");
    let mut cmd = String::new();
    for (ci, sc) in enc.step_constraints.iter().enumerate() {
        let mut smt = replace_ident(&sc.smt, "s_cur", &s_prev);
        smt = replace_ident(&smt, "s_next", &s_d);
        for sk in &sc.skolems {
            let sk_d = format!("{}_sc{d}_{ci}", sk.name);
            sk.declare_as(&sk_d, &mut cmd);
            smt = replace_ident(&smt, &sk.name, &sk_d);
        }
        for ax in &sc.axioms {
            let mut a = replace_ident(ax, "s_cur", &s_prev);
            a = replace_ident(&a, "s_next", &s_d);
            for sk in &sc.skolems {
                a = replace_ident(&a, &sk.name, &format!("{}_sc{d}_{ci}", sk.name));
            }
            writeln!(cmd, "(assert {a})").unwrap();
        }
        writeln!(cmd, "(assert {smt})").unwrap();
    }
    session.send(&cmd)
}

/// Declares `s_{d}` and `act_{d}` and asserts that `(s_{d-1} -> s_{d})` is one of `branches`.
/// Returns, per branch, the renamed argument `(name, ty, smt_expr)` for decoding.
fn assert_step(
    enc: &Encoded<'_>,
    session: &mut Session,
    branches: &[Branch],
    prev_state: Option<&str>,
    d: usize,
) -> Result<StepBranchArgs, String> {
    let mut cmd = String::new();
    writeln!(cmd, "(declare-const s_{d} {})", enc.state_sort).unwrap();
    writeln!(cmd, "(declare-const act_{d} Int)").unwrap();
    let mut disj = Vec::with_capacity(branches.len());
    let mut per_branch_args = Vec::with_capacity(branches.len());

    for (bi, b) in branches.iter().enumerate() {
        let tag = format!("d{d}_b{bi}");
        let rename_all = |mut s: String| -> String {
            if let Some(prev) = prev_state {
                s = replace_ident(&s, "s_cur", prev);
            }
            for sk in &b.skolems {
                s = replace_ident(&s, &sk.name, &format!("{}_{tag}", sk.name));
            }
            s
        };
        for sk in &b.skolems {
            sk.declare_as(&format!("{}_{tag}", sk.name), &mut cmd);
        }
        let mut parts = vec![format!("(= act_{d} {bi})")];
        for ax in &b.axioms {
            parts.push(rename_all(ax.clone()));
        }
        let guard = rename_all(b.guard.clone());
        if guard != "true" {
            parts.push(guard);
        }
        let next = rename_all(b.next.clone());
        parts.push(format!("(= s_{d} {next})"));
        disj.push(smt_and(&parts));

        let renamed_args =
            b.args.iter().map(|(n, ty, expr)| (n.clone(), *ty, rename_all(expr.clone()))).collect();
        per_branch_args.push(renamed_args);
    }

    writeln!(cmd, "(assert {})", smt_or(&disj)).unwrap();
    session.send(&cmd)?;
    Ok(per_branch_args)
}

fn check_depth(
    enc: &Encoded<'_>,
    session: &mut Session,
    state_ty: usize,
    d: usize,
    step_branch_args: &[StepBranchArgs],
    is_init: bool,
) -> Result<Option<SymbolicOutcome>, String> {
    let s_d = format!("s_{d}");

    // 1. Check state range types (`TypeOK`) first (RFD0001 order).
    if enc.state_typeok {
        session.push()?;
        session.send(&format!("(assert (not (typeok_{state_ty} {s_d})))\n"))?;
        match session.check_sat()? {
            CheckSat::Unsat => session.pop()?,
            CheckSat::Sat => {
                let trace = decode_trace(enc, session, d, step_branch_args)?;
                session.pop()?;
                return Ok(Some(SymbolicOutcome::InvariantViolated {
                    name: "State types".to_owned(),
                    trace,
                }));
            }
            CheckSat::Unknown(reason) => {
                session.pop()?;
                return Ok(Some(SymbolicOutcome::Unknown { depth: d, reason }));
            }
        }
    }

    // 2. Check invariants in declaration order.
    for inv in &enc.invariants {
        if let Some(outcome) = check_state_pred(enc, session, inv, d, step_branch_args, false)? {
            return Ok(Some(outcome));
        }
    }

    // 3. On depth 0, check initial properties.
    if is_init {
        for prop in &enc.initial_props {
            if let Some(outcome) = check_state_pred(enc, session, prop, d, step_branch_args, true)?
            {
                return Ok(Some(outcome));
            }
        }
    }

    // 4. On depth >= 1, check step properties (skipping stutters `s_{d-1} == s_d`).
    if d >= 1 {
        let s_prev = format!("s_{}", d - 1);
        for sp in &enc.step_properties {
            session.push()?;
            let mut cmd = String::new();
            let mut smt = replace_ident(&sp.smt, "s_cur", &s_prev);
            smt = replace_ident(&smt, "s_next", &s_d);
            for sk in &sp.skolems {
                let sk_d = format!("{}_sp{d}", sk.name);
                sk.declare_as(&sk_d, &mut cmd);
                smt = replace_ident(&smt, &sk.name, &sk_d);
            }
            for ax in &sp.axioms {
                let mut a = replace_ident(ax, "s_cur", &s_prev);
                a = replace_ident(&a, "s_next", &s_d);
                for sk in &sp.skolems {
                    a = replace_ident(&a, &sk.name, &format!("{}_sp{d}", sk.name));
                }
                writeln!(cmd, "(assert {a})").unwrap();
            }
            writeln!(cmd, "(assert (not (= {s_prev} {s_d})))").unwrap();
            writeln!(cmd, "(assert (not {smt}))").unwrap();
            session.send(&cmd)?;
            match session.check_sat()? {
                CheckSat::Unsat => session.pop()?,
                CheckSat::Sat => {
                    let trace = decode_trace(enc, session, d, step_branch_args)?;
                    session.pop()?;
                    return Ok(Some(SymbolicOutcome::PropertyViolated {
                        name: sp.name.clone(),
                        trace,
                    }));
                }
                CheckSat::Unknown(reason) => {
                    session.pop()?;
                    return Ok(Some(SymbolicOutcome::Unknown { depth: d, reason }));
                }
            }
        }
    }

    Ok(None)
}

fn check_state_pred(
    enc: &Encoded<'_>,
    session: &mut Session,
    pred: &NamedPred,
    d: usize,
    step_branch_args: &[StepBranchArgs],
    as_property: bool,
) -> Result<Option<SymbolicOutcome>, String> {
    let s_d = format!("s_{d}");
    session.push()?;
    let mut cmd = String::new();
    let mut smt = replace_ident(&pred.smt, "s_cur", &s_d);
    for sk in &pred.skolems {
        let sk_d = format!("{}_p{d}", sk.name);
        sk.declare_as(&sk_d, &mut cmd);
        smt = replace_ident(&smt, &sk.name, &sk_d);
    }
    for ax in &pred.axioms {
        let mut a = replace_ident(ax, "s_cur", &s_d);
        for sk in &pred.skolems {
            a = replace_ident(&a, &sk.name, &format!("{}_p{d}", sk.name));
        }
        writeln!(cmd, "(assert {a})").unwrap();
    }
    writeln!(cmd, "(assert (not {smt}))").unwrap();
    session.send(&cmd)?;
    match session.check_sat()? {
        CheckSat::Unsat => {
            session.pop()?;
            Ok(None)
        }
        CheckSat::Sat => {
            let trace = decode_trace(enc, session, d, step_branch_args)?;
            session.pop()?;
            let outcome = if as_property {
                SymbolicOutcome::PropertyViolated { name: pred.name.clone(), trace }
            } else {
                SymbolicOutcome::InvariantViolated { name: pred.name.clone(), trace }
            };
            Ok(Some(outcome))
        }
        CheckSat::Unknown(reason) => {
            session.pop()?;
            Ok(Some(SymbolicOutcome::Unknown { depth: d, reason }))
        }
    }
}

fn decode_trace(
    enc: &Encoded<'_>,
    session: &mut Session,
    d: usize,
    step_branch_args: &[StepBranchArgs],
) -> Result<Vec<DecodedState>, String> {
    let mut trace = Vec::with_capacity(d + 1);
    for (step, branch_args) in step_branch_args.iter().enumerate().take(d + 1) {
        let s_var = format!("s_{step}");
        if step == 0 {
            trace.push(decode_state(enc, session, &s_var, None, &[])?);
        } else {
            let bi = decode_int(session, &format!("act_{step}"))? as usize;
            let action = enc.next_branches.get(bi).map(|b| b.action);
            let args = branch_args.get(bi).map(Vec::as_slice).unwrap_or(&[]);
            trace.push(decode_state(enc, session, &s_var, action, args)?);
        }
    }
    Ok(trace)
}
