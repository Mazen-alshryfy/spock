//! The compiled engine's search (RFD0004): breadth first, level by level, on every core, with
//! the counts and the counterexample a one-worker TLC gives.
//!
//! Workers claim runs of the frontier and expand them with compiled code. A successor goes
//! into the one seen set with its position: the index of its parent in the frontier and its
//! own index among the parent's successors. A state found again in the same level keeps the
//! least position it was found at, which is where a one-worker search finds it first; the
//! next frontier is the level's new states sorted by position, so every level is in TLC's
//! order. A problem cuts the level: what lies after it in that order doesn't count, and the
//! counts are the ones a one-worker search reports when it stops there.

use std::{
    sync::{
        Arc, Barrier, Condvar, Mutex,
        atomic::{AtomicBool, AtomicU32, AtomicUsize, Ordering},
    },
    time::{Duration, Instant},
};

use spock_check::{Options, Outcome, Report, State};
use spock_eval::{Cx, EvalError, Model};

use crate::{
    code::{Code, Entry},
    compile::{MAX_UNROLLED, Program, UNROLLED, Unsupported, compile},
    convert::to_value,
    hash,
    rt::Heap,
    seen::{Inserted, SeenSet, StateId},
    store::Store,
    vm::Vm,
    word::Word,
};

/// Bits of a position for the successor's index; the rest are the parent's.
const SUCC_BITS: u32 = 24;
/// Frontier states a worker claims at once.
const CLAIM: usize = 32;

/// A state's words as the seen set stores them. A model without variables has one state,
/// stored as a word of zeros.
fn as_u32(words: &[Word]) -> &[u32] {
    if words.is_empty() {
        return &[0, 0];
    }
    // SAFETY: a `Word` is a `u64` (`repr(transparent)`), so its memory is two `u32`s.
    unsafe { std::slice::from_raw_parts(words.as_ptr().cast::<u32>(), words.len() * 2) }
}

fn as_words(words: &[u32]) -> &[Word] {
    debug_assert!(words.as_ptr().cast::<u64>().is_aligned() && words.len().is_multiple_of(2));
    // SAFETY: the seen set's entries are 8-aligned, and a state is whole words.
    unsafe { std::slice::from_raw_parts(words.as_ptr().cast::<Word>(), words.len() / 2) }
}

enum Problem {
    /// A state the constraints exclude violates an invariant: TLC still checks it.
    Invariant(String, Vec<Word>),
    ImpliedAction(String, Vec<Word>),
    Deadlock,
    Error(String),
}

struct Level {
    frontier: Arc<[StateId]>,
    /// Each arena's length when the level began: states past it are new in this level.
    watermarks: Vec<usize>,
    claim: AtomicUsize,
    /// The frontier index of the first problem found yet: later states don't matter.
    cut: AtomicUsize,
    /// Each frontier state's successors.
    counts: Vec<AtomicU32>,
}

#[derive(Default)]
struct Found {
    new: Vec<StateId>,
    /// New states that violate an invariant, or fail evaluating one.
    violations: Vec<(StateId, Result<String, EvalError>)>,
    /// The first problem met, by position.
    event: Option<(u64, Problem)>,
}

/// Lets a worker grow the tables while every other one waits.
struct Grow {
    requested: AtomicBool,
    /// Workers in the level, workers waiting, and how many times the tables grew.
    state: Mutex<(usize, usize, u64)>,
    cv: Condvar,
}

struct Shared<'a> {
    workers: usize,
    code: &'a Code,
    program: &'a Program,
    model: &'a Model,
    seen: &'a SeenSet,
    store: &'a Store,
    start: Barrier,
    end: Barrier,
    level: Mutex<Option<Arc<Level>>>,
    found: Mutex<Vec<Found>>,
    grow: Grow,
    done: AtomicBool,
}

impl Shared<'_> {
    fn needs_growth(&self) -> bool {
        self.seen.len() * 2 > self.seen.capacity() || self.store.len() * 2 > self.store.capacity()
    }

    /// # Safety
    ///
    /// No other thread may use the tables until it returns.
    unsafe fn grow_tables(&self) {
        while self.seen.len() * 2 > self.seen.capacity() {
            // SAFETY: the caller guarantees no one else uses the tables.
            unsafe { self.seen.grow() };
        }
        while self.store.len() * 2 > self.store.capacity() {
            let log2 = self.store.capacity().trailing_zeros() + 1;
            // SAFETY: as above.
            unsafe { self.store.grow(log2) };
        }
    }

    /// Waits for every worker in the level to stop, and grows the tables.
    fn park(&self) {
        let mut state = self.grow.state.lock().expect("the grow lock");
        if !self.grow.requested.load(Ordering::Acquire) {
            return;
        }
        state.1 += 1;
        if state.1 == state.0 {
            // SAFETY: every other worker in the level waits here, and the rest are done.
            unsafe { self.grow_tables() };
            self.grow.requested.store(false, Ordering::Release);
            state.1 = 0;
            state.2 += 1;
            self.grow.cv.notify_all();
        } else {
            let generation = state.2;
            while state.2 == generation {
                state = self.grow.cv.wait(state).expect("the grow lock");
            }
        }
    }

    /// A worker is done with the level. If the others wait to grow the tables, it grows them.
    fn leave(&self) {
        let mut state = self.grow.state.lock().expect("the grow lock");
        state.0 -= 1;
        if self.grow.requested.load(Ordering::Acquire) && state.0 > 0 && state.1 == state.0 {
            // SAFETY: every worker still in the level waits in `park`.
            unsafe { self.grow_tables() };
            self.grow.requested.store(false, Ordering::Release);
            state.1 = 0;
            state.2 += 1;
            self.grow.cv.notify_all();
        }
    }
}

/// The first of the checks that fails, in `cur` or on the step to `next`.
fn failing<'s>(
    vm: &mut Vm<'_, 's>,
    heap: &mut Heap<'s>,
    checks: &[(String, Entry)],
    cur: &[Word],
    next: Option<&[Word]>,
) -> Result<Option<String>, EvalError> {
    for (name, entry) in checks {
        if !vm.holds(heap, entry, cur, next).map_err(|e| e.context(name))? {
            return Ok(Some(name.clone()));
        }
    }
    Ok(None)
}

/// Checks the model with the compiled engine, or says why it can't.
pub fn check(model: &Model, options: &Options) -> Result<Report, Unsupported> {
    let report = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn_scoped(s, || run(model, options))
            .expect("a thread")
            .join()
            .expect("the search")
    })?;
    // Compiled code can't walk every `\A`; where it met one it can't, the interpreter checks
    // the model.
    if let Outcome::Error { message, .. } = &report.outcome
        && message.contains(UNROLLED)
    {
        return Err(Unsupported(format!(
            "\\A in an action over more than {MAX_UNROLLED} bindings, whose body may hold more than once"
        )));
    }
    Ok(report)
}

fn run(model: &Model, options: &Options) -> Result<Report, Unsupported> {
    let started = Instant::now();
    let workers = options.workers.clamp(1, 255);
    let vars = model.interp.program.vars.len();
    let store = Store::new(20, workers + 1);
    let mut heap = Heap::new(store.writer(0));
    // Without a next-state relation there is nothing to compile: only assumptions to check.
    let compiled = if model.next.is_some() { Some(compile(model, &mut heap)?) } else { None };
    let report = |distinct: usize, generated: u64, depth: u32, outcome: Outcome| Report {
        distinct: distinct as u64,
        generated,
        depth,
        outcome,
        elapsed: started.elapsed(),
    };
    for assumption in &model.assumptions {
        match model.interp.eval_bool(assumption.expr, &assumption.env, Cx::CONSTANT) {
            Ok(true) => {}
            Ok(false) => {
                return Ok(report(
                    0,
                    0,
                    0,
                    Outcome::AssumptionFalse { name: assumption.name.clone() },
                ));
            }
            Err(err) => {
                let message = format!("evaluating {}: {err}", assumption.name);
                return Ok(report(0, 0, 0, Outcome::Error { message, trace: Vec::new() }));
            }
        }
    }
    let Some((code, program)) = compiled else {
        return Ok(report(0, 0, 0, Outcome::Ok));
    };
    let seen = SeenSet::new(2 * vars.max(1), 20, workers + 1);
    let values = |words: &[Word]| -> State {
        words.iter().map(|w| to_value(&store, *w)).collect::<Vec<_>>().into()
    };

    // Initial states, in the order TLC finds them.
    let mut walk = Vm::new(&code, &model.interp);
    let mut checks = Vm::new(&code, &model.interp);
    let mut writer = seen.writer(workers);
    let mut initial = Vec::new();
    let mut generated = 0u64;
    let mut outcome = None;
    let result = walk.run(&mut heap, &program.init, &[], &mut |heap, state| {
        generated += 1;
        let in_model = failing(&mut checks, heap, &program.constraints, state, None)?.is_none();
        let mut new = false;
        if in_model {
            let words = as_u32(state);
            if let Inserted::New(id) =
                writer.insert(words, hash::words(words), initial.len() as u64)
            {
                initial.push(id);
                new = true;
            }
        }
        if new || !in_model {
            if let Some(name) = failing(&mut checks, heap, &program.invariants, state, None)? {
                outcome = Some(Outcome::InvariantViolated { name, trace: vec![values(state)] });
                return Ok(false);
            }
            if let Some(name) = failing(&mut checks, heap, &program.implied_inits, state, None)? {
                outcome = Some(Outcome::PropertyViolated { name, trace: vec![values(state)] });
                return Ok(false);
            }
        }
        if seen.len() * 2 > seen.capacity() || store.len() * 2 > store.capacity() {
            // SAFETY: no worker runs yet, and this thread isn't inserting.
            unsafe {
                while seen.len() * 2 > seen.capacity() {
                    seen.grow();
                }
                while store.len() * 2 > store.capacity() {
                    store.grow(store.capacity().trailing_zeros() + 1);
                }
            }
        }
        Ok(true)
    });
    drop(walk);
    drop(checks);
    if let Err(err) = result {
        let message = format!("computing the initial states: {err}");
        return Ok(report(
            initial.len(),
            generated,
            1,
            Outcome::Error { message, trace: Vec::new() },
        ));
    }
    if let Some(outcome) = outcome {
        return Ok(report(initial.len(), generated, 1, outcome));
    }

    let shared = Shared {
        workers,
        code: &code,
        program: &program,
        model,
        seen: &seen,
        store: &store,
        start: Barrier::new(workers + 1),
        end: Barrier::new(workers + 1),
        level: Mutex::new(None),
        found: Mutex::new(Vec::new()),
        grow: Grow {
            requested: AtomicBool::new(false),
            state: Mutex::new((0, 0, 0)),
            cv: Condvar::new(),
        },
        done: AtomicBool::new(false),
    };
    std::thread::scope(|s| {
        for w in 0..workers {
            let shared = &shared;
            std::thread::Builder::new()
                .stack_size(256 << 20)
                .spawn_scoped(s, move || worker(shared, w))
                .expect("a worker thread");
        }
        let mut search = Search {
            shared: &shared,
            frontiers: vec![initial.into()],
            distinct: 0,
            generated,
            started,
            last_progress: started,
            options,
        };
        search.distinct = search.frontiers[0].len();
        let (outcome, depth) = search.levels();
        shared.done.store(true, Ordering::Release);
        shared.start.wait();
        Ok(report(search.distinct, search.generated, depth, outcome))
    })
}

struct Search<'a, 'm> {
    shared: &'a Shared<'m>,
    /// Every level's states, in TLC's order.
    frontiers: Vec<Arc<[StateId]>>,
    distinct: usize,
    generated: u64,
    started: Instant,
    last_progress: Instant,
    options: &'a Options,
}

impl Search<'_, '_> {
    fn levels(&mut self) -> (Outcome, u32) {
        let shared = self.shared;
        let mut depth = u32::from(!self.frontiers[0].is_empty());
        loop {
            let frontier = self.frontiers.last().expect("a frontier").clone();
            if frontier.is_empty() {
                return (Outcome::Ok, depth);
            }
            let arenas = shared.workers + 1;
            let level = Arc::new(Level {
                watermarks: (0..arenas).map(|w| shared.seen.arena_len(w)).collect(),
                claim: AtomicUsize::new(0),
                cut: AtomicUsize::new(usize::MAX),
                counts: (0..frontier.len()).map(|_| AtomicU32::new(0)).collect(),
                frontier: frontier.clone(),
            });
            *shared.level.lock().expect("the level") = Some(level.clone());
            *shared.grow.state.lock().expect("the grow lock") = (shared.workers, 0, 0);
            shared.start.wait();
            shared.end.wait();
            if shared.needs_growth() {
                // SAFETY: the workers wait at the start barrier.
                unsafe { shared.grow_tables() };
            }
            shared.grow.requested.store(false, Ordering::Release);
            let found = std::mem::take(&mut *shared.found.lock().expect("found"));
            if let Some(outcome) = self.problem(&level, &found) {
                return (outcome, depth + 1);
            }
            let mut new: Vec<(u64, StateId)> = found
                .iter()
                .flat_map(|f| f.new.iter().map(|id| (shared.seen.mark(*id), *id)))
                .collect();
            new.sort_unstable();
            self.generated +=
                level.counts.iter().map(|c| u64::from(c.load(Ordering::Relaxed))).sum::<u64>();
            self.distinct += new.len();
            if !new.is_empty() {
                depth += 1;
            }
            self.frontiers.push(new.into_iter().map(|(_, id)| id).collect());
            if let Some(max) = self.options.max_distinct
                && self.distinct as u64 > max
            {
                let message = format!("stopped after {max} distinct states");
                return (Outcome::Error { message, trace: Vec::new() }, depth);
            }
            self.progress(depth);
        }
    }

    fn progress(&mut self, depth: u32) {
        if self.options.progress && self.last_progress.elapsed() >= Duration::from_secs(1) {
            self.last_progress = Instant::now();
            eprintln!(
                "depth {depth}: {} distinct, {} generated, {} on the queue, {:.1?}",
                self.distinct,
                self.generated,
                self.frontiers.last().map_or(0, |f| f.len()),
                self.started.elapsed()
            );
        }
    }

    fn values(&self, id: StateId) -> State {
        let shared = self.shared;
        // SAFETY: every id here came from this set.
        let vars = shared.model.interp.program.vars.len();
        let words = &as_words(unsafe { shared.seen.get(id) })[..vars];
        words.iter().map(|w| to_value(shared.store, *w)).collect::<Vec<_>>().into()
    }

    /// The states from an initial state to `id`, a state of level `level`.
    fn trace(&self, mut level: usize, mut id: StateId) -> Vec<State> {
        let mut trace = Vec::new();
        loop {
            trace.push(self.values(id));
            if level == 0 {
                break;
            }
            let parent = (self.shared.seen.mark(id) >> SUCC_BITS) as usize;
            id = self.frontiers[level - 1][parent];
            level -= 1;
        }
        trace.reverse();
        trace
    }

    /// The level's first problem in TLC's order, with the counts truncated to it.
    fn problem(&mut self, level: &Level, found: &[Found]) -> Option<Outcome> {
        let seen = self.shared.seen;
        let violation = found
            .iter()
            .flat_map(|f| f.violations.iter())
            .map(|(id, result)| (seen.mark(*id), *id, result))
            .min_by_key(|(mark, ..)| *mark);
        let event = found.iter().filter_map(|f| f.event.as_ref()).min_by_key(|(pos, _)| *pos);
        if violation.is_none() && event.is_none() {
            return None;
        }
        let mut marks: Vec<u64> =
            found.iter().flat_map(|f| f.new.iter().map(|id| seen.mark(*id))).collect();
        marks.sort_unstable();
        let before = |pos: u64| -> u64 {
            let parent = (pos >> SUCC_BITS) as usize;
            level.counts[..parent].iter().map(|c| u64::from(c.load(Ordering::Relaxed))).sum()
        };
        let depth = self.frontiers.len() - 1;
        let parent_of = |pos: u64| level.frontier[(pos >> SUCC_BITS) as usize];
        // An invariant of a new state comes first if it was found before the event, or by the
        // same successor: TLC checks invariants before implied actions.
        if let Some((mark, id, result)) = violation
            && event.is_none_or(|(pos, _)| mark <= *pos)
        {
            self.distinct += marks.partition_point(|m| *m <= mark);
            self.generated += before(mark) + (mark & ((1 << SUCC_BITS) - 1)) + 1;
            let mut trace = self.trace(depth, parent_of(mark));
            trace.push(self.values(id));
            return Some(match result {
                Ok(name) => Outcome::InvariantViolated { name: name.clone(), trace },
                Err(err) => {
                    Outcome::Error { message: format!("evaluating an invariant: {err}"), trace }
                }
            });
        }
        let (pos, problem) = event.expect("an event");
        let index = pos & ((1 << SUCC_BITS) - 1);
        let found_before = match problem {
            Problem::ImpliedAction(..) => marks.partition_point(|m| *m <= *pos),
            _ => marks.partition_point(|m| *m < *pos),
        };
        self.distinct += found_before;
        self.generated += before(*pos)
            + index
            + match problem {
                Problem::Deadlock | Problem::Error(_) => 0,
                _ => 1,
            };
        let mut trace = self.trace(depth, parent_of(*pos));
        let store = self.shared.store;
        let values = |words: &[Word]| -> State {
            words.iter().map(|w| to_value(store, *w)).collect::<Vec<_>>().into()
        };
        Some(match problem {
            Problem::Invariant(name, state) => {
                trace.push(values(state));
                Outcome::InvariantViolated { name: name.clone(), trace }
            }
            Problem::ImpliedAction(name, state) => {
                trace.push(values(state));
                Outcome::PropertyViolated { name: name.clone(), trace }
            }
            Problem::Deadlock => Outcome::Deadlock { trace },
            Problem::Error(message) => Outcome::Error { message: message.clone(), trace },
        })
    }
}

fn worker(shared: &Shared, w: usize) {
    let mut heap = Heap::new(shared.store.writer(w + 1));
    let mut writer = shared.seen.writer(w);
    let mut walk = Vm::new(shared.code, &shared.model.interp);
    let mut checks = Vm::new(shared.code, &shared.model.interp);
    loop {
        shared.start.wait();
        if shared.done.load(Ordering::Acquire) {
            return;
        }
        let level = shared.level.lock().expect("the level").clone().expect("a level");
        let mut found = Found::default();
        expand_level(shared, &level, &mut heap, &mut writer, &mut walk, &mut checks, &mut found);
        shared.found.lock().expect("found").push(found);
        shared.leave();
        shared.end.wait();
    }
}

#[allow(clippy::too_many_arguments)]
fn expand_level<'s>(
    shared: &Shared<'s>,
    level: &Level,
    heap: &mut Heap<'s>,
    writer: &mut crate::seen::Writer,
    walk: &mut Vm<'_, 's>,
    checks: &mut Vm<'_, 's>,
    found: &mut Found,
) {
    let (program, seen) = (shared.program, shared.seen);
    let vars = shared.model.interp.program.vars.len();
    let n = level.frontier.len();
    loop {
        let start = level.claim.fetch_add(CLAIM, Ordering::Relaxed);
        if start >= n || start > level.cut.load(Ordering::Relaxed) {
            return;
        }
        for p in start..(start + CLAIM).min(n) {
            if p > level.cut.load(Ordering::Relaxed) {
                return;
            }
            if shared.grow.requested.load(Ordering::Acquire) {
                shared.park();
            }
            // SAFETY: frontier ids came from this set.
            let cur = &as_words(unsafe { seen.get(level.frontier[p]) })[..vars];
            let mut k = 0u32;
            let mut event = None;
            let result = walk.run(heap, &program.next, cur, &mut |heap, succ| {
                let at = k;
                k += 1;
                assert!(at < 1 << SUCC_BITS, "a state with more than 2^24 successors");
                let in_model = failing(checks, heap, &program.constraints, succ, None)?.is_none()
                    && failing(checks, heap, &program.action_constraints, cur, Some(succ))?
                        .is_none();
                if !in_model
                    && let Some(name) = failing(checks, heap, &program.invariants, succ, None)?
                {
                    event = Some((at, Problem::Invariant(name, succ.to_vec())));
                    return Ok(false);
                }
                if in_model {
                    let pos = ((p as u64) << SUCC_BITS) | u64::from(at);
                    let words = as_u32(succ);
                    match writer.insert(words, hash::words(words), pos) {
                        Inserted::New(id) => {
                            found.new.push(id);
                            let checked = failing(checks, heap, &program.invariants, succ, None);
                            if !matches!(checked, Ok(None)) {
                                found
                                    .violations
                                    .push((id, checked.map(|v| v.expect("a violation"))));
                                level.cut.fetch_min(p, Ordering::Relaxed);
                                // Nothing after it in this state's successors comes first.
                                return Ok(false);
                            }
                        }
                        Inserted::Seen(id) => {
                            if id.index() >= level.watermarks[id.worker()] {
                                seen.lower_mark(id, pos);
                            }
                        }
                    }
                }
                // TLC counts a new state as found before it checks the step's implied actions
                // (`Worker.addElement`), so a state that violates one still counts.
                if let Some(name) =
                    failing(checks, heap, &program.implied_actions, cur, Some(succ))?
                {
                    event = Some((at, Problem::ImpliedAction(name, succ.to_vec())));
                    return Ok(false);
                }
                Ok(true)
            });
            level.counts[p].store(k, Ordering::Relaxed);
            match result {
                Err(err) => {
                    event = Some((
                        k,
                        Problem::Error(format!("computing the successors of a state: {err}")),
                    ));
                }
                Ok(_) if k == 0 && shared.model.check_deadlock => {
                    event = Some((0, Problem::Deadlock))
                }
                Ok(_) => {}
            }
            if let Some((at, problem)) = event {
                let pos = ((p as u64) << SUCC_BITS) | u64::from(at);
                if found.event.as_ref().is_none_or(|(old, _)| pos < *old) {
                    found.event = Some((pos, problem));
                }
                level.cut.fetch_min(p, Ordering::Relaxed);
            }
            if p % 16 == 0 && shared.needs_growth() {
                shared.grow.requested.store(true, Ordering::Release);
            }
        }
    }
}
