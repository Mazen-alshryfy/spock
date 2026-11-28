//! Explores a model breadth first and checks it, with TLC's semantics (RFD0001).
//!
//! The search goes level by level. Each level has three phases: the frontier's states are
//! expanded in parallel against the states seen before the level; the new states are merged
//! in frontier order, so a state's parent and number are the ones a one-worker search gives;
//! then the new states' invariants are checked in parallel. Results don't depend on the
//! number of workers, and the problem reported is the first a one-worker TLC would meet.
//!
//! The counts are TLC's: every generated state counts, initial states and duplicates
//! included; distinct states are the states in the model (allowed by the constraints); the
//! depth is the number of levels.

use std::{
    sync::Arc,
    time::{Duration, Instant},
};

use rayon::prelude::*;
use rustc_hash::FxHashMap;
use spock_eval::{Check, Cx, EvalError, Model, Value, enumerate, value::Perm};

/// A state: the value of each variable, in declaration order.
pub type State = Arc<[Value]>;

pub struct Options {
    pub workers: usize,
    /// Print a line to stderr after each level that took the search past another second.
    pub progress: bool,
    /// Stop with an error once this many distinct states are found.
    pub max_distinct: Option<u64>,
}

impl Default for Options {
    fn default() -> Self {
        let workers = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
        Self { workers, progress: false, max_distinct: None }
    }
}

#[derive(Debug)]
pub struct Report {
    pub distinct: u64,
    pub generated: u64,
    pub depth: u32,
    pub outcome: Outcome,
    pub elapsed: Duration,
}

#[derive(Debug)]
pub enum Outcome {
    /// Every state was explored and nothing was violated.
    Ok,
    AssumptionFalse {
        name: String,
    },
    /// `trace` is a shortest behavior to the violating state.
    InvariantViolated {
        name: String,
        trace: Vec<State>,
    },
    /// A property's initial predicate or `[][A]_v` is violated. TLC gives this the exit
    /// code it gives liveness violations.
    PropertyViolated {
        name: String,
        trace: Vec<State>,
    },
    Deadlock {
        trace: Vec<State>,
    },
    /// Evaluation failed. `trace` leads to the state being explored, if any.
    Error {
        message: String,
        trace: Vec<State>,
    },
}

impl Outcome {
    /// The exit code RFD0001 gives the outcome, which is TLC's.
    pub fn exit_code(&self) -> i32 {
        match self {
            Outcome::Ok => 0,
            Outcome::AssumptionFalse { .. } => 10,
            Outcome::Deadlock { .. } => 11,
            Outcome::InvariantViolated { .. } => 12,
            Outcome::PropertyViolated { .. } => 13,
            Outcome::Error { .. } => 150,
        }
    }
}

const NO_PARENT: u32 = u32::MAX;

/// Every distinct state found, in the order found, and the state each was found from.
#[derive(Default)]
struct Store {
    states: Vec<State>,
    parents: Vec<u32>,
    /// The states found, by what they are found as ([`Explorer::key`]).
    seen: FxHashMap<State, u32>,
}

impl Store {
    /// Adds `state`, found as `key`, if nothing was found as `key` before, and returns its
    /// number.
    fn insert(&mut self, state: State, key: State, parent: u32) -> Option<u32> {
        use std::collections::hash_map::Entry;
        match self.seen.entry(key) {
            Entry::Occupied(_) => None,
            Entry::Vacant(entry) => {
                let id = self.states.len() as u32;
                self.states.push(state);
                self.parents.push(parent);
                entry.insert(id);
                Some(id)
            }
        }
    }

    /// The states from an initial state to `id`.
    fn trace(&self, mut id: u32) -> Vec<State> {
        let mut trace = Vec::new();
        while id != NO_PARENT {
            trace.push(self.states[id as usize].clone());
            id = self.parents[id as usize];
        }
        trace.reverse();
        trace
    }
}

/// What went wrong, and where in a one-worker search's order: the frontier position of the
/// state being expanded, and the successor's index among its successors.
struct Event {
    at: (usize, u32),
    problem: Problem,
}

enum Problem {
    /// A state the constraints exclude violates an invariant: TLC still checks it.
    Invariant(String, State),
    ImpliedAction(String, State),
    Deadlock,
    Error(String),
}

#[derive(Default)]
struct Expansion {
    /// Successors in the model that weren't seen before this level, with their index and
    /// what they are found as.
    fresh: Vec<(u32, State, State)>,
    generated: u64,
    event: Option<Event>,
}

/// The first of the checks that `holds` rejects.
fn first_failing(
    checks: &[Check],
    mut holds: impl FnMut(&Check) -> Result<bool, EvalError>,
) -> Result<Option<String>, EvalError> {
    for check in checks {
        if !holds(check).map_err(|e| e.context(&check.name))? {
            return Ok(Some(check.name.clone()));
        }
    }
    Ok(None)
}

struct Explorer<'m> {
    model: &'m Model,
    options: &'m Options,
    store: Store,
    generated: u64,
    started: Instant,
    last_progress: Instant,
}

/// Checks the model.
pub fn check(model: &Model, options: &Options) -> Report {
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(options.workers.max(1))
        .stack_size(256 << 20)
        .build()
        .expect("a thread pool");
    pool.install(|| {
        let started = Instant::now();
        let mut explorer = Explorer {
            model,
            options,
            store: Store::default(),
            generated: 0,
            started,
            last_progress: started,
        };
        let (outcome, depth) = explorer.run();
        Report {
            distinct: explorer.store.states.len() as u64,
            generated: explorer.generated,
            depth,
            outcome,
            elapsed: started.elapsed(),
        }
    })
}

impl Explorer<'_> {
    fn interp(&self) -> &spock_eval::Interp {
        &self.model.interp
    }

    fn holds_in(&self, checks: &[Check], state: &[Value]) -> Result<Option<String>, EvalError> {
        first_failing(checks, |c| self.interp().eval_bool(c.expr, &c.env, Cx::state(state)))
    }

    fn holds_on_step(
        &self,
        checks: &[Check],
        cur: &[Value],
        next: &[Value],
    ) -> Result<Option<String>, EvalError> {
        first_failing(checks, |c| self.interp().eval_bool(c.expr, &c.env, Cx::step(cur, next)))
    }

    fn run(&mut self) -> (Outcome, u32) {
        let model = self.model;
        for assumption in &model.assumptions {
            match self.interp().eval_bool(assumption.expr, &assumption.env, Cx::CONSTANT) {
                Ok(true) => {}
                Ok(false) => {
                    return (Outcome::AssumptionFalse { name: assumption.name.clone() }, 0);
                }
                Err(err) => {
                    let message = format!("evaluating {}: {err}", assumption.name);
                    return (Outcome::Error { message, trace: Vec::new() }, 0);
                }
            }
        }
        let Some((next, next_env)) = &model.next else {
            return (Outcome::Ok, 0);
        };
        let next: &'static spock_eval::ir::Expr = next;
        if let Some(outcome) = self.initial_states() {
            return (outcome, 1);
        }
        let mut frontier: Vec<u32> = (0..self.store.states.len() as u32).collect();
        let mut depth = u32::from(!frontier.is_empty());
        while !frontier.is_empty() {
            let expansions: Vec<Expansion> = frontier
                .par_iter()
                .map(|&id| self.expand(&self.store.states[id as usize], next, next_env))
                .collect();
            let (next_frontier, outcome) = self.merge(&frontier, expansions);
            if let Some(outcome) = outcome {
                return (outcome, depth + 1);
            }
            if !next_frontier.is_empty() {
                depth += 1;
            }
            if let Some(max) = self.options.max_distinct
                && self.store.states.len() as u64 > max
            {
                let message = format!("stopped after {max} distinct states");
                return (Outcome::Error { message, trace: Vec::new() }, depth);
            }
            frontier = next_frontier;
            self.progress(depth, frontier.len());
        }
        (Outcome::Ok, depth)
    }

    /// What a state is found as: itself; with SYMMETRY, the least state a permutation
    /// relates it to; with VIEW, the view's value in that state. TLC fingerprints the same
    /// (`TLCStateMut.fingerPrint`), and keeps exploring the state it found.
    fn key(&self, state: &State) -> Result<State, EvalError> {
        let model = self.model;
        let least = if model.symmetry.is_empty() {
            state.clone()
        } else {
            least_permutation(&model.symmetry, state)
        };
        match &model.view {
            None => Ok(least),
            Some(view) => {
                let value = model.interp.eval(view.expr, &view.env, Cx::state(&least))?;
                Ok(Arc::from([value]))
            }
        }
    }

    fn progress(&mut self, depth: u32, queued: usize) {
        if self.options.progress && self.last_progress.elapsed() >= Duration::from_secs(1) {
            self.last_progress = Instant::now();
            eprintln!(
                "depth {depth}: {} distinct, {} generated, {queued} on the queue, {:.1?}",
                self.store.states.len(),
                self.generated,
                self.started.elapsed()
            );
        }
    }

    fn initial_states(&mut self) -> Option<Outcome> {
        let model = self.model;
        let mut outcome = None;
        let mut generated = 0;
        let mut store = std::mem::take(&mut self.store);
        let result = enumerate::initial_states(&model.interp, &model.init, &mut |state| {
            generated += 1;
            let state: State = state.into();
            let in_model = self.holds_in(&model.constraints, &state)?.is_none();
            let id = if in_model {
                let key = self.key(&state)?;
                store.insert(state.clone(), key, NO_PARENT)
            } else {
                None
            };
            if id.is_some() || !in_model {
                let trace = || id.map(|id| store.trace(id)).unwrap_or_else(|| vec![state.clone()]);
                if let Some(name) = self.holds_in(&model.invariants, &state)? {
                    outcome = Some(Outcome::InvariantViolated { name, trace: trace() });
                    return Ok(false);
                }
                if let Some(name) = self.holds_in(&model.implied_inits, &state)? {
                    outcome = Some(Outcome::PropertyViolated { name, trace: trace() });
                    return Ok(false);
                }
            }
            Ok(true)
        });
        self.store = store;
        self.generated += generated;
        if let Err(err) = result {
            return Some(Outcome::Error {
                message: format!("computing the initial states: {err}"),
                trace: Vec::new(),
            });
        }
        outcome
    }

    /// The successors of `cur` that may be new, and the first problem met.
    fn expand(
        &self,
        cur: &State,
        next: &'static spock_eval::ir::Expr,
        env: &spock_eval::Env,
    ) -> Expansion {
        let model = self.model;
        let mut expansion = Expansion::default();
        let mut index = 0u32;
        let mut event = None;
        let result = enumerate::successors(&model.interp, next, env, cur, &mut |succ| {
            let at = index;
            index += 1;
            let succ: State = succ.into();
            let in_model = self.holds_in(&model.constraints, &succ)?.is_none()
                && self.holds_on_step(&model.action_constraints, cur, &succ)?.is_none();
            if !in_model && let Some(name) = self.holds_in(&model.invariants, &succ)? {
                event = Some((at, Problem::Invariant(name, succ)));
                return Ok(false);
            }
            // TLC counts a new state as found before it checks the step's implied actions
            // (`Worker.addElement`), so a state that violates one still counts.
            if in_model {
                let key = self.key(&succ)?;
                if !self.store.seen.contains_key(&key) {
                    expansion.fresh.push((at, succ.clone(), key));
                }
            }
            if let Some(name) = self.holds_on_step(&model.implied_actions, cur, &succ)? {
                event = Some((at, Problem::ImpliedAction(name, succ)));
                return Ok(false);
            }
            Ok(true)
        });
        expansion.generated = u64::from(index);
        if let Err(err) = result {
            event = Some((
                index,
                Problem::Error(format!("computing the successors of a state: {err}")),
            ));
        } else if index == 0 && model.check_deadlock {
            event = Some((0, Problem::Deadlock));
        }
        expansion.event = event.map(|(index, problem)| Event { at: (0, index), problem });
        expansion
    }

    /// Adds the level's new states in a one-worker search's order, checks their invariants,
    /// and returns the next frontier, or what went wrong first.
    fn merge(
        &mut self,
        frontier: &[u32],
        expansions: Vec<Expansion>,
    ) -> (Vec<u32>, Option<Outcome>) {
        let first_new = self.store.states.len();
        let mut new_at: Vec<(usize, u32)> = Vec::new();
        let mut event: Option<Event> = None;
        let mut generated_before = Vec::with_capacity(expansions.len());
        for (pos, expansion) in expansions.into_iter().enumerate() {
            generated_before.push(self.generated);
            // The successor an event is about is found only if it violated an implied action.
            let found_until = expansion.event.as_ref().map(|e| match e.problem {
                Problem::ImpliedAction(..) => e.at.1 + 1,
                _ => e.at.1,
            });
            for (index, succ, key) in expansion.fresh {
                if found_until.is_some_and(|until| index >= until) {
                    break;
                }
                if self.store.insert(succ, key, frontier[pos]).is_some() {
                    new_at.push((pos, index));
                }
            }
            self.generated += expansion.generated;
            if let Some(mut e) = expansion.event {
                e.at.0 = pos;
                event = Some(e);
                break;
            }
        }

        let new_ids: Vec<u32> = (first_new as u32..self.store.states.len() as u32).collect();
        let violations: Vec<Option<Result<String, EvalError>>> = new_ids
            .par_iter()
            .map(|&id| {
                self.holds_in(&self.model.invariants, &self.store.states[id as usize]).transpose()
            })
            .collect();
        let violation = violations.into_iter().enumerate().find_map(|(i, v)| v.map(|v| (i, v)));
        // An invariant of a new state comes first if it was found before the event, or by the
        // same successor: TLC checks invariants before implied actions.
        if let Some((i, result)) = violation
            && event.as_ref().is_none_or(|e| new_at[i] <= e.at)
        {
            let (pos, index) = new_at[i];
            self.truncate(first_new + i + 1, generated_before[pos] + u64::from(index) + 1);
            let trace = self.store.trace(new_ids[i]);
            let outcome = match result {
                Ok(name) => Outcome::InvariantViolated { name, trace },
                Err(err) => {
                    Outcome::Error { message: format!("evaluating an invariant: {err}"), trace }
                }
            };
            return (Vec::new(), Some(outcome));
        }
        if let Some(Event { at: (pos, index), problem }) = event {
            let parent = frontier[pos];
            let mut trace = self.store.trace(parent);
            let found = |at: (usize, u32)| match problem {
                Problem::ImpliedAction(..) => at <= (pos, index),
                _ => at < (pos, index),
            };
            let new_before = new_at.iter().take_while(|&&at| found(at)).count();
            let generated = match problem {
                Problem::Deadlock | Problem::Error(_) => generated_before[pos] + u64::from(index),
                _ => generated_before[pos] + u64::from(index) + 1,
            };
            self.truncate(first_new + new_before, generated);
            let outcome = match problem {
                Problem::Invariant(name, state) => {
                    trace.push(state);
                    Outcome::InvariantViolated { name, trace }
                }
                Problem::ImpliedAction(name, state) => {
                    trace.push(state);
                    Outcome::PropertyViolated { name, trace }
                }
                Problem::Deadlock => Outcome::Deadlock { trace },
                Problem::Error(message) => Outcome::Error { message, trace },
            };
            return (Vec::new(), Some(outcome));
        }
        (new_ids, None)
    }

    /// Forgets what a one-worker search wouldn't have found before stopping, so the counts
    /// are the ones TLC reports.
    fn truncate(&mut self, distinct: usize, generated: u64) {
        self.store.states.truncate(distinct);
        self.store.seen.retain(|_, id| (*id as usize) < distinct);
        self.store.parents.truncate(distinct);
        self.generated = generated;
    }
}

/// The least state, in value order, that `state` or a permutation of it is. A permutation
/// stops being compared at the first variable where it is greater, as in TLC.
fn least_permutation(perms: &[Perm], state: &State) -> State {
    let mut least: Option<Vec<Value>> = None;
    'perms: for perm in perms {
        let mut permuted = Vec::with_capacity(state.len());
        let mut order = std::cmp::Ordering::Equal;
        for (i, value) in state.iter().enumerate() {
            let image = value.permute(perm);
            if order.is_eq() {
                order = image.cmp(least.as_ref().map_or(&state[i], |least| &least[i]));
                if order.is_gt() {
                    continue 'perms;
                }
            }
            permuted.push(image);
        }
        if order.is_lt() {
            least = Some(permuted);
        }
    }
    least.map_or_else(|| state.clone(), State::from)
}

/// `1234567` as `1,234,567`.
pub fn thousands(n: u64) -> String {
    let digits = n.to_string();
    let mut out = String::with_capacity(digits.len() + digits.len() / 3);
    for (i, c) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(c);
    }
    out
}

/// The report as `spock check` prints it (RFD0001): the counts, the verdict, and the
/// behavior that leads to a violation.
pub fn render(model: &Model, report: &Report) -> String {
    use std::fmt::Write;
    let mut out = String::new();
    let _ = writeln!(
        out,
        "Checked {} distinct states ({} generated), depth {}, in {:.2?}.",
        thousands(report.distinct),
        thousands(report.generated),
        report.depth,
        report.elapsed
    );
    let trace = match &report.outcome {
        Outcome::Ok => {
            let deadlock = if model.check_deadlock { ", no deadlock" } else { "" };
            let _ = writeln!(out, "No invariant violated{deadlock}.");
            if !model.unchecked.is_empty() {
                let _ = writeln!(
                    out,
                    "Not checked, because spock doesn't check liveness yet: {}.",
                    model.unchecked.join(", ")
                );
            }
            return out;
        }
        Outcome::AssumptionFalse { name } => {
            let _ = writeln!(out, "Assumption {name} is false.");
            return out;
        }
        Outcome::InvariantViolated { name, trace } => {
            let _ = writeln!(
                out,
                "Invariant {name} is violated, by this behavior of {} states:",
                trace.len()
            );
            trace
        }
        Outcome::PropertyViolated { name, trace } => {
            let _ = writeln!(
                out,
                "Property {name} is violated, by this behavior of {} states:",
                trace.len()
            );
            trace
        }
        Outcome::Deadlock { trace } => {
            let _ = writeln!(out, "Deadlock reached, by this behavior of {} states:", trace.len());
            trace
        }
        Outcome::Error { message, trace } => {
            let _ = writeln!(out, "Error: {message}");
            if !trace.is_empty() {
                let _ = writeln!(out, "The behavior up to the error:");
            }
            trace
        }
    };
    for (i, state) in trace.iter().enumerate() {
        let _ = writeln!(out, "State {}:", i + 1);
        for (name, value) in model.vars().iter().zip(state.iter()) {
            let _ = writeln!(out, "  /\\ {name} = {value}");
        }
    }
    out
}
