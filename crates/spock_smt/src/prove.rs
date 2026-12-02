//! Automatic inductive invariant proofs via SMT (RFD0009, Slice 2–3).
//!
//! Splits initiation (`Init => Ind`), consecution (`Ind /\ Next => Ind'`, per `(action, conjunct)`),
//! safety (`Ind => Invariants`), and step properties (`Ind /\ Next => StepProperties`) into
//! independent small SMT-LIB2 queries executed in parallel with `rayon`, decoding any `sat`
//! response into a concrete two-state counterexample to induction (CTI).

use std::{
    fmt::Write as _,
    time::{Duration, Instant},
};

use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use spock_ir::{ActionId, Program, Span};

use crate::{
    decode::{DecodedState, decode_state},
    encode::{Branch, Encoded, NamedPred, encode},
    solver::{CheckSat, Session, Solver},
};

/// Options for [`prove`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProveOptions {
    pub solver: Solver,
    /// Per-obligation solver timeout.
    pub timeout: Duration,
    /// Maximum parallel solver workers (0 = rayon default).
    pub workers: usize,
    /// Check that `assumptions` are satisfiable (catches vacuous proofs).
    pub check_vacuity: bool,
    /// Record SMT-LIB2 transcripts for debugging (`--dump-smt`).
    pub dump_smt: bool,
}

impl Default for ProveOptions {
    fn default() -> Self {
        ProveOptions {
            solver: Solver::Z3,
            timeout: Duration::from_secs(10),
            workers: 0,
            check_vacuity: true,
            dump_smt: false,
        }
    }
}

/// Kind of proof obligation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ObligationKind {
    Vacuity,
    InitType,
    InitInductive,
    InitProperty,
    StepType,
    StepInductive,
    SafetyInvariant,
    StepProperty,
}

/// A concrete counterexample to induction (or to initiation / safety implication).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Cti {
    /// Pre-state (satisfying `Ind`), None for initiation obligations.
    pub pre: Option<DecodedState>,
    /// Post-state (or initial state for initiation), with action + args when a step ran.
    pub post: Option<DecodedState>,
}

/// A failed proof obligation with its decoded counterexample.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Failure {
    pub kind: ObligationKind,
    /// Human-readable obligation label, e.g. `State::rm_prepare preserves State::inv#2`.
    pub label: String,
    pub action: Option<ActionId>,
    pub target: String,
    pub cti: Cti,
    pub smt: Option<String>,
}

/// An obligation the solver could not decide (`unknown` or timeout).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnknownObligation {
    pub kind: ObligationKind,
    pub label: String,
    pub reason: String,
    pub smt: Option<String>,
}

/// Summary outcome of [`prove`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProveOutcome {
    /// Every obligation was proved (`unsat`), and assumptions (if checked) are satisfiable.
    Proved,
    /// One or more obligations failed (`sat`) with concrete counterexamples.
    Failed { failures: Vec<Failure> },
    /// No obligation failed, but one or more returned `unknown` or timed out.
    Unknown { unknowns: Vec<UnknownObligation> },
    /// Encoding or solver error.
    Error { message: String, span: Option<Span> },
}

impl ProveOutcome {
    /// Exit code matching RFD0009 (0 proved, 12 invariant/inductive failed, 13 step property
    /// failed, 15 unknown, 150 error).
    pub fn exit_code(&self) -> i32 {
        match self {
            ProveOutcome::Proved => 0,
            ProveOutcome::Failed { failures } => {
                if failures.iter().all(|f| {
                    matches!(f.kind, ObligationKind::StepProperty | ObligationKind::InitProperty)
                }) {
                    13
                } else {
                    12
                }
            }
            ProveOutcome::Unknown { .. } => 15,
            ProveOutcome::Error { .. } => 150,
        }
    }
}

/// Full report of [`prove`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProveReport {
    pub obligations: usize,
    pub proved: usize,
    pub failed: usize,
    pub unknown: usize,
    /// Map fields automatically proved total on their key types and added to `TypeOK`.
    pub proved_total_maps: Vec<String>,
    pub elapsed: Duration,
    pub outcome: ProveOutcome,
}

enum VcResult {
    Proved,
    Failed(Failure),
    Unknown(UnknownObligation),
    Error(String),
}

struct VcTask {
    kind: ObligationKind,
    label: String,
    action: Option<ActionId>,
    target: String,
    /// Assertions and declarations specific to this obligation (after `preamble` + assumptions).
    body: String,
    /// Whether `s_cur` is declared (pre-state) and `s_next` is declared (post-state).
    has_pre: bool,
    has_post: bool,
    step_args: Vec<(String, spock_ir::Ty, String)>,
}

/// Proves the safety invariants, step properties, and initial properties of `program`'s model
/// by induction using an external SMT solver.
pub fn prove(program: &Program, options: &ProveOptions) -> ProveReport {
    let started = Instant::now();
    let enc = match encode(program) {
        Ok(enc) => enc,
        Err(err) => {
            return ProveReport {
                obligations: 0,
                proved: 0,
                failed: 0,
                unknown: 0,
                proved_total_maps: Vec::new(),
                elapsed: started.elapsed(),
                outcome: ProveOutcome::Error { message: err.message, span: err.span },
            };
        }
    };

    // 1. Optional vacuity check on assumptions.
    if options.check_vacuity && !enc.assumptions.is_empty() {
        match check_assumptions_sat(&enc, options) {
            Ok(CheckSat::Sat) => {}
            Ok(CheckSat::Unsat) => {
                return ProveReport {
                    obligations: 1,
                    proved: 0,
                    failed: 1,
                    unknown: 0,
                    proved_total_maps: Vec::new(),
                    elapsed: started.elapsed(),
                    outcome: ProveOutcome::Failed {
                        failures: vec![Failure {
                            kind: ObligationKind::Vacuity,
                            label: "assumptions are contradictory (vacuous proof)".to_owned(),
                            action: None,
                            target: "assumptions".to_owned(),
                            cti: Cti { pre: None, post: None },
                            smt: None,
                        }],
                    },
                };
            }
            Ok(CheckSat::Unknown(reason)) => {
                return ProveReport {
                    obligations: 1,
                    proved: 0,
                    failed: 0,
                    unknown: 1,
                    proved_total_maps: Vec::new(),
                    elapsed: started.elapsed(),
                    outcome: ProveOutcome::Unknown {
                        unknowns: vec![UnknownObligation {
                            kind: ObligationKind::Vacuity,
                            label: "assumptions satisfiability check".to_owned(),
                            reason,
                            smt: None,
                        }],
                    },
                };
            }
            Err(message) => {
                return ProveReport {
                    obligations: 0,
                    proved: 0,
                    failed: 0,
                    unknown: 0,
                    proved_total_maps: Vec::new(),
                    elapsed: started.elapsed(),
                    outcome: ProveOutcome::Error { message, span: None },
                };
            }
        }
    }

    // 2. Automatically prove total-map domain invariants for `State` map fields (soundness:
    //    only kept if Z3 proves both `Init => dom_f` and `TypeOK /\ dom_f /\ Next => dom_f'`).
    let (proved_dom_fns, proved_total_maps) = match prove_total_maps(&enc, options) {
        Ok(res) => res,
        Err(message) => {
            return ProveReport {
                obligations: 0,
                proved: 0,
                failed: 0,
                unknown: 0,
                proved_total_maps: Vec::new(),
                elapsed: started.elapsed(),
                outcome: ProveOutcome::Error { message, span: None },
            };
        }
    };

    // 3. Build all proof obligations.
    let tasks = build_tasks(&enc, &proved_dom_fns);
    let total = tasks.len();

    // 4. Execute obligations in parallel.
    let run_all = || -> Vec<VcResult> {
        tasks.par_iter().map(|task| run_task(&enc, task, options)).collect()
    };
    let results = if options.workers > 0 {
        match rayon::ThreadPoolBuilder::new().num_threads(options.workers).build() {
            Ok(pool) => pool.install(run_all),
            Err(e) => {
                return ProveReport {
                    obligations: total,
                    proved: 0,
                    failed: 0,
                    unknown: 0,
                    proved_total_maps,
                    elapsed: started.elapsed(),
                    outcome: ProveOutcome::Error { message: e.to_string(), span: None },
                };
            }
        }
    } else {
        run_all()
    };

    let mut proved = 0;
    let mut failures = Vec::new();
    let mut unknowns = Vec::new();
    for res in results {
        match res {
            VcResult::Proved => proved += 1,
            VcResult::Failed(f) => failures.push(f),
            VcResult::Unknown(u) => unknowns.push(u),
            VcResult::Error(message) => {
                return ProveReport {
                    obligations: total,
                    proved,
                    failed: failures.len(),
                    unknown: unknowns.len(),
                    proved_total_maps,
                    elapsed: started.elapsed(),
                    outcome: ProveOutcome::Error { message, span: None },
                };
            }
        }
    }

    let outcome = if !failures.is_empty() {
        ProveOutcome::Failed { failures }
    } else if !unknowns.is_empty() {
        ProveOutcome::Unknown { unknowns }
    } else {
        ProveOutcome::Proved
    };
    let failed = match &outcome {
        ProveOutcome::Failed { failures } => failures.len(),
        _ => 0,
    };
    let unknown = match &outcome {
        ProveOutcome::Unknown { unknowns } => unknowns.len(),
        _ => 0,
    };

    ProveReport {
        obligations: total,
        proved,
        failed,
        unknown,
        proved_total_maps,
        elapsed: started.elapsed(),
        outcome,
    }
}

fn assumptions_smt(enc: &Encoded<'_>) -> String {
    let mut out = String::new();
    for (_, a) in &enc.assumptions {
        writeln!(out, "(assert {a})").unwrap();
    }
    out
}

fn check_assumptions_sat(enc: &Encoded<'_>, options: &ProveOptions) -> Result<CheckSat, String> {
    let mut session = Session::start(options.solver, options.timeout, false)?;
    session.send(&enc.preamble)?;
    session.send(&assumptions_smt(enc))?;
    session.check_sat()
}

/// Proves which `State` map fields are inductively total on their key type.
fn prove_total_maps(
    enc: &Encoded<'_>,
    options: &ProveOptions,
) -> Result<(Vec<String>, Vec<String>), String> {
    if enc.total_map_candidates.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    let mut active: Vec<(String, String)> = enc
        .total_map_candidates
        .iter()
        .map(|(_, name, fn_name)| (fn_name.clone(), name.clone()))
        .collect();
    let state_ty =
        enc.program.tys.iter().position(|t| *t == spock_ir::Type::Def(enc.program.state)).unwrap();
    let typeok = |s: &str| {
        if enc.state_typeok { format!("(typeok_{state_ty} {s})") } else { "true".to_owned() }
    };

    // Quick fixpoint: keep only candidates preserved by both `init` and all `next` branches.
    // Usually converges in 1 pass (<10 ms).
    let mut session =
        Session::start(options.solver, options.timeout.min(Duration::from_secs(2)), false)?;
    session.send(&enc.preamble)?;
    session.send(&assumptions_smt(enc))?;

    loop {
        let mut keep = Vec::with_capacity(active.len());
        let mut dropped = false;
        for (fn_name, field_name) in &active {
            // 1. Check `Init => fn_name(s_next)` for every init branch.
            let mut ok = true;
            for b in &enc.init_branches {
                session.push()?;
                let mut q = String::new();
                for (n, s) in &b.skolems {
                    writeln!(q, "(declare-const {n} {s})").unwrap();
                }
                for ax in &b.axioms {
                    writeln!(q, "(assert {ax})").unwrap();
                }
                writeln!(q, "(assert {})", b.guard).unwrap();
                writeln!(q, "(declare-const s_next {})", enc.state_sort).unwrap();
                writeln!(q, "(assert (= s_next {}))", b.next).unwrap();
                writeln!(q, "(assert (not ({fn_name} s_next)))").unwrap();
                session.send(&q)?;
                let sat = session.check_sat()?;
                session.pop()?;
                if sat != CheckSat::Unsat {
                    ok = false;
                    break;
                }
            }
            if !ok {
                dropped = true;
                continue;
            }
            // 2. Check `TypeOK(s_cur) /\ all active(s_cur) /\ Next => fn_name(s_next)`.
            for b in &enc.next_branches {
                session.push()?;
                let mut q = String::new();
                writeln!(q, "(declare-const s_cur {})", enc.state_sort).unwrap();
                if enc.state_typeok {
                    writeln!(q, "(assert {})", typeok("s_cur")).unwrap();
                }
                for (afn, _) in &active {
                    writeln!(q, "(assert ({afn} s_cur))").unwrap();
                }
                for (n, s) in &b.skolems {
                    writeln!(q, "(declare-const {n} {s})").unwrap();
                }
                for ax in &b.axioms {
                    writeln!(q, "(assert {ax})").unwrap();
                }
                writeln!(q, "(assert {})", b.guard).unwrap();
                writeln!(q, "(declare-const s_next {})", enc.state_sort).unwrap();
                writeln!(q, "(assert (= s_next {}))", b.next).unwrap();
                writeln!(q, "(assert (not ({fn_name} s_next)))").unwrap();
                session.send(&q)?;
                let sat = session.check_sat()?;
                session.pop()?;
                if sat != CheckSat::Unsat {
                    ok = false;
                    break;
                }
            }
            if ok {
                keep.push((fn_name.clone(), field_name.clone()));
            } else {
                dropped = true;
            }
        }
        active = keep;
        if !dropped || active.is_empty() {
            break;
        }
    }

    let fns = active.iter().map(|(f, _)| f.clone()).collect();
    let names = active.into_iter().map(|(_, n)| n).collect();
    Ok((fns, names))
}

fn build_tasks(enc: &Encoded<'_>, proved_dom_fns: &[String]) -> Vec<VcTask> {
    let mut tasks = Vec::new();
    let state_ty =
        enc.program.tys.iter().position(|t| *t == spock_ir::Type::Def(enc.program.state)).unwrap();
    let typeok_call = |var: &str| format!("(typeok_{state_ty} {var})");

    // Pre-state assumptions for consecution and implication: `TypeOK(s_cur) /\ doms(s_cur) /\ Ind(s_cur)`.
    let mut pre_block = String::new();
    writeln!(pre_block, "(declare-const s_cur {})", enc.state_sort).unwrap();
    if enc.state_typeok {
        writeln!(pre_block, "(assert {})", typeok_call("s_cur")).unwrap();
    }
    for d in proved_dom_fns {
        writeln!(pre_block, "(assert ({d} s_cur))").unwrap();
    }
    for ind in &enc.inductive {
        for (n, s) in &ind.skolems {
            writeln!(pre_block, "(declare-const {n} {s})").unwrap();
        }
        for ax in &ind.axioms {
            writeln!(pre_block, "(assert {ax})").unwrap();
        }
        writeln!(pre_block, "(assert {})", ind.smt).unwrap();
    }

    // Rename `s_cur` -> `s_next` in state predicates when asserting the negated post-state goal.
    let at_next = |pred: &NamedPred| -> (Vec<(String, String)>, Vec<String>, String) {
        let rename = |s: &str| replace_ident(s, "s_cur", "s_next");
        let skolems =
            pred.skolems.iter().map(|(n, s)| (format!("{n}_post"), s.clone())).collect::<Vec<_>>();
        let mut smt = rename(&pred.smt);
        let mut axioms: Vec<String> = pred.axioms.iter().map(|a| rename(a)).collect();
        for (old, _) in &pred.skolems {
            let new = format!("{old}_post");
            smt = replace_ident(&smt, old, &new);
            for ax in &mut axioms {
                *ax = replace_ident(ax, old, &new);
            }
        }
        (skolems, axioms, smt)
    };

    // 1. Initiation: for each `init` branch, check TypeOK, each inductive conjunct, and initial_props.
    for (bi, b) in enc.init_branches.iter().enumerate() {
        let branch_name = format!("{}#{}", enc.program.actions[b.action.index()].name, bi + 1);
        let init_prefix = branch_smt(enc, b, false);

        if enc.state_typeok {
            let mut body = init_prefix.clone();
            writeln!(body, "(assert (not {}))", typeok_call("s_next")).unwrap();
            tasks.push(VcTask {
                kind: ObligationKind::InitType,
                label: format!("{branch_name} satisfies State types"),
                action: Some(b.action),
                target: "State types".to_owned(),
                body,
                has_pre: false,
                has_post: true,
                step_args: b.args.clone(),
            });
        }
        for ind in &enc.inductive {
            let (sk, ax, post_smt) = at_next(ind);
            let mut body = init_prefix.clone();
            for (n, s) in sk {
                writeln!(body, "(declare-const {n} {s})").unwrap();
            }
            for a in ax {
                writeln!(body, "(assert {a})").unwrap();
            }
            writeln!(body, "(assert (not {post_smt}))").unwrap();
            tasks.push(VcTask {
                kind: ObligationKind::InitInductive,
                label: format!("{branch_name} establishes {}", ind.name),
                action: Some(b.action),
                target: ind.name.clone(),
                body,
                has_pre: false,
                has_post: true,
                step_args: b.args.clone(),
            });
        }
        for prop in &enc.initial_props {
            let (sk, ax, post_smt) = at_next(prop);
            let mut body = init_prefix.clone();
            for (n, s) in sk {
                writeln!(body, "(declare-const {n} {s})").unwrap();
            }
            for a in ax {
                writeln!(body, "(assert {a})").unwrap();
            }
            writeln!(body, "(assert (not {post_smt}))").unwrap();
            tasks.push(VcTask {
                kind: ObligationKind::InitProperty,
                label: format!("{branch_name} satisfies {}", prop.name),
                action: Some(b.action),
                target: prop.name.clone(),
                body,
                has_pre: false,
                has_post: true,
                step_args: b.args.clone(),
            });
        }
    }

    // 2. Consecution: for each `next` branch, check TypeOK, each inductive conjunct, and step_properties.
    for b in &enc.next_branches {
        let act_name = &enc.program.actions[b.action.index()].name;
        let step_prefix = format!("{pre_block}{}", branch_smt(enc, b, true));

        if enc.state_typeok {
            let mut body = step_prefix.clone();
            writeln!(body, "(assert (not {}))", typeok_call("s_next")).unwrap();
            tasks.push(VcTask {
                kind: ObligationKind::StepType,
                label: format!("{act_name} preserves State types"),
                action: Some(b.action),
                target: "State types".to_owned(),
                body,
                has_pre: true,
                has_post: true,
                step_args: b.args.clone(),
            });
        }
        for ind in &enc.inductive {
            let (sk, ax, post_smt) = at_next(ind);
            let mut body = step_prefix.clone();
            for (n, s) in sk {
                writeln!(body, "(declare-const {n} {s})").unwrap();
            }
            for a in ax {
                writeln!(body, "(assert {a})").unwrap();
            }
            writeln!(body, "(assert (not {post_smt}))").unwrap();
            tasks.push(VcTask {
                kind: ObligationKind::StepInductive,
                label: format!("{act_name} preserves {}", ind.name),
                action: Some(b.action),
                target: ind.name.clone(),
                body,
                has_pre: true,
                has_post: true,
                step_args: b.args.clone(),
            });
        }
        for sp in &enc.step_properties {
            let mut body = step_prefix.clone();
            for (n, s) in &sp.skolems {
                writeln!(body, "(declare-const {n} {s})").unwrap();
            }
            for a in &sp.axioms {
                writeln!(body, "(assert {a})").unwrap();
            }
            // Stuttering steps (`s_cur == s_next`) satisfy every step property `[][P]_vars`.
            writeln!(body, "(assert (not (= s_cur s_next)))").unwrap();
            writeln!(body, "(assert (not {}))", sp.smt).unwrap();
            tasks.push(VcTask {
                kind: ObligationKind::StepProperty,
                label: format!("{act_name} satisfies {}", sp.name),
                action: Some(b.action),
                target: sp.name.clone(),
                body,
                has_pre: true,
                has_post: true,
                step_args: b.args.clone(),
            });
        }
    }

    // 3. Implication: `Ind(s_cur) => Inv(s_cur)` for every invariant not already identical to Ind.
    //    (When `inductive` is a separate setting in `spock_ir`, this checks `Ind => Invariants`;
    //     for `always(state)` temporal properties it already checks `Ind => prop`.)
    for inv in &enc.invariants {
        let mut body = pre_block.clone();
        for (n, s) in &inv.skolems {
            writeln!(body, "(declare-const {n} {s})").unwrap();
        }
        for a in &inv.axioms {
            writeln!(body, "(assert {a})").unwrap();
        }
        writeln!(body, "(assert (not {}))", inv.smt).unwrap();
        tasks.push(VcTask {
            kind: ObligationKind::SafetyInvariant,
            label: format!("inductive implies {}", inv.name),
            action: None,
            target: inv.name.clone(),
            body,
            has_pre: true,
            has_post: false,
            step_args: Vec::new(),
        });
    }

    tasks
}

fn branch_smt(enc: &Encoded<'_>, b: &Branch, _has_pre: bool) -> String {
    let mut out = String::new();
    for (n, s) in &b.skolems {
        writeln!(out, "(declare-const {n} {s})").unwrap();
    }
    for ax in &b.axioms {
        writeln!(out, "(assert {ax})").unwrap();
    }
    if b.guard != "true" {
        writeln!(out, "(assert {})", b.guard).unwrap();
    }
    writeln!(out, "(declare-const s_next {})", enc.state_sort).unwrap();
    writeln!(out, "(assert (= s_next {}))", b.next).unwrap();
    out
}

fn run_task(enc: &Encoded<'_>, task: &VcTask, options: &ProveOptions) -> VcResult {
    let mut session = match Session::start(options.solver, options.timeout, options.dump_smt) {
        Ok(s) => s,
        Err(e) => return VcResult::Error(e),
    };
    let mut send = || -> Result<CheckSat, String> {
        session.send(&enc.preamble)?;
        session.send(&assumptions_smt(enc))?;
        session.send(&task.body)?;
        session.check_sat()
    };
    match send() {
        Ok(CheckSat::Unsat) => VcResult::Proved,
        Ok(CheckSat::Sat) => {
            let pre = if task.has_pre {
                decode_state(enc, &mut session, "s_cur", None, &[]).ok()
            } else {
                None
            };
            let post = if task.has_post {
                decode_state(enc, &mut session, "s_next", task.action, &task.step_args).ok()
            } else {
                None
            };
            VcResult::Failed(Failure {
                kind: task.kind,
                label: task.label.clone(),
                action: task.action,
                target: task.target.clone(),
                cti: Cti { pre, post },
                smt: session.transcript().map(str::to_owned),
            })
        }
        Ok(CheckSat::Unknown(reason)) => VcResult::Unknown(UnknownObligation {
            kind: task.kind,
            label: task.label.clone(),
            reason,
            smt: session.transcript().map(str::to_owned),
        }),
        Err(e) => VcResult::Error(e),
    }
}

/// Replaces whole-identifier occurrences of `from` with `to` in an SMT-LIB2 string.
pub(crate) fn replace_ident(input: &str, from: &str, to: &str) -> String {
    let bytes = input.as_bytes();
    let fbytes = from.as_bytes();
    let mut out = String::with_capacity(input.len());
    let mut i = 0;
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    while i < bytes.len() {
        if bytes[i..].starts_with(fbytes) {
            let before_ok = i == 0 || !is_id(bytes[i - 1]);
            let after_i = i + fbytes.len();
            let after_ok = after_i == bytes.len() || !is_id(bytes[after_i]);
            if before_ok && after_ok {
                out.push_str(to);
                i = after_i;
                continue;
            }
        }
        out.push(bytes[i] as char);
        i += 1;
    }
    out
}
