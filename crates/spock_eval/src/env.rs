//! What evaluation binds names to, and the states it reads.
//!
//! Operator arguments are passed by name, as TLC's lazy values are: a parameter is bound to
//! its argument and the caller's environment, and evaluated where it is used, in the states of
//! that use. That is what `Op(x)'` means, and it keeps an argument the operator never uses
//! from failing. A thunk's value is remembered while the states it reads stay the same
//! ([`Cx::key`]), as TLC remembers a lazy value's: never while a state is being built, whose
//! partial assignment changes between uses.

use std::{
    cell::{Cell, RefCell},
    collections::HashMap,
    sync::{
        Arc, Mutex, OnceLock,
        atomic::{AtomicU64, Ordering},
    },
};

use rustc_hash::FxHashMap;

use crate::{
    ir::{Binder, Builtin, Expr, LocalId, OpId, Param},
    value::Value,
};

/// The bindings in scope, innermost first: bound variables, parameters and `LET` definitions.
#[derive(Clone, Default)]
pub struct Env(Option<Arc<Node>>);

struct Node {
    id: LocalId,
    slot: Slot,
    next: Env,
}

impl Env {
    pub fn push(&self, id: LocalId, slot: Slot) -> Env {
        Env(Some(Arc::new(Node { id, slot, next: self.clone() })))
    }

    /// Binds the innermost name to `slot` instead, in place, when nothing else holds this
    /// environment: a quantifier's loop then allocates one binding, not one per element.
    pub fn rebind(&mut self, slot: Slot) -> bool {
        match self.0.as_mut().and_then(Arc::get_mut) {
            Some(node) => {
                node.slot = slot;
                true
            }
            None => false,
        }
    }

    /// Every binding, innermost first, shadowed ones included.
    pub fn bindings(&self) -> Vec<(LocalId, &Slot)> {
        let mut out = Vec::new();
        let mut node = self.0.as_deref();
        while let Some(n) = node {
            out.push((n.id, &n.slot));
            node = n.next.0.as_deref();
        }
        out
    }

    pub fn get(&self, id: LocalId) -> Option<&Slot> {
        let mut node = self.0.as_deref();
        while let Some(n) = node {
            if n.id == id {
                return Some(&n.slot);
            }
            node = n.next.0.as_deref();
        }
        None
    }
}

#[derive(Clone)]
pub enum Slot {
    Value(Value),
    /// An argument or a `LET` definition without parameters, evaluated where it is used.
    Thunk(Arc<Thunk>),
    /// An operator parameter or a `LET` operator.
    Op(OpVal),
    /// `LET f[x \in S] == body`.
    FnDef(Arc<FnClosure>),
}

pub struct Thunk {
    pub expr: &'static Expr,
    pub env: Env,
    /// The value in the first states it was forced in. Reading it is one load, so a thunk
    /// every worker forces, such as one in a property's environment, isn't contended.
    value: OnceLock<(StatesKey, Value)>,
}

impl Slot {
    /// `expr`, to be evaluated in `env` where it is used.
    pub fn thunk(expr: &'static Expr, env: Env) -> Slot {
        Slot::Thunk(Arc::new(Thunk { expr, env, value: OnceLock::new() }))
    }
}

impl Thunk {
    /// The thunk's value where `cx` evaluates it, if it was computed there: in the same
    /// states, or in the same current state when it read only that.
    pub fn remembered(&self, cx: Cx) -> Option<Value> {
        let (key, _) = self.value.get()?;
        cx.names(*key).then(|| self.value.get().map(|(_, v)| v.clone())).flatten()
    }

    pub fn remember(&self, key: StatesKey, v: Value) {
        let _ = self.value.set((key, v));
    }
}

thread_local! {
    static OPS: RefCell<OpMemo> = RefCell::default();
    static NEXT_READS: Cell<u64> = const { Cell::new(0) };
}

/// How many times this thread has read a state being built. If an evaluation doesn't change
/// it, the evaluation read only complete states, and its value can be remembered for them.
pub fn next_reads() -> u64 {
    NEXT_READS.get()
}

pub fn note_next_read() {
    NEXT_READS.set(NEXT_READS.get() + 1);
}

/// The values of operators without parameters this thread computed in one pair of states.
/// Such an operator's value depends only on the states, so Paxos's `votes`, used many times
/// in each step of `V!Next`, is computed once per step. Each thread keeps its own.
#[derive(Default)]
struct OpMemo {
    states: Option<u64>,
    values: FxHashMap<(OpId, bool), Value>,
}

/// The value of the operator `op`, without parameters, in the states `key` names, if this
/// thread computed it there.
pub fn remembered_op(key: StatesKey, op: OpId) -> Option<Value> {
    OPS.with_borrow(|memo| {
        if memo.states != Some(key.epoch) {
            return None;
        }
        memo.values.get(&(op, key.primed)).cloned()
    })
}

pub fn remember_op(key: StatesKey, op: OpId, v: Value) {
    OPS.with_borrow_mut(|memo| {
        if memo.states != Some(key.epoch) {
            memo.states = Some(key.epoch);
            memo.values.clear();
        }
        memo.values.insert((op, key.primed), v);
    });
}

/// An operator as a value: what an operator parameter is bound to.
#[derive(Clone)]
pub enum OpVal {
    /// A module operator, with its leading instance parameters bound.
    User {
        op: OpId,
        leading: Arc<[Slot]>,
    },
    Builtin(Builtin),
    Closure(Arc<Closure>),
}

/// A `LAMBDA` or a `LET` operator, with the environment it was defined in.
pub struct Closure {
    pub params: &'static [Param],
    pub body: &'static Expr,
    pub env: Env,
    /// A `LET` operator's own name, so it may call itself.
    pub self_id: Option<LocalId>,
}

/// `LET f[x \in S] == body`, with the environment it was defined in.
pub struct FnClosure {
    pub binders: &'static [Binder],
    /// The body applies the function.
    pub recursive: bool,
    pub body: &'static Expr,
    pub env: Env,
    pub self_id: LocalId,
    pub memo: Mutex<Memo>,
}

/// The applications of a `LET` function already computed, and the states they were computed
/// in: a different state empties it.
#[derive(Default)]
pub struct Memo {
    states: Option<StatesKey>,
    values: HashMap<Value, Value>,
}

impl Memo {
    /// `x`'s value where `cx` evaluates it, if it was computed there.
    pub fn get(&self, cx: Cx, x: &Value) -> Option<Value> {
        if self.states.is_some_and(|key| cx.names(key)) {
            self.values.get(x).cloned()
        } else {
            None
        }
    }

    pub fn insert(&mut self, states: StatesKey, x: Value, v: Value) {
        if self.states != Some(states) {
            self.states = Some(states);
            self.values.clear();
        }
        self.values.insert(x, v);
    }
}

/// Which states an evaluation reads, by identity, so a memo is never used in other states:
/// a number no other pair of states gets, and whether the evaluation is inside a prime, where
/// unprimed variables read the next state. Constant evaluation is number 0.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StatesKey {
    epoch: u64,
    primed: bool,
}

/// A number for a new pair of states. Each thread takes numbers from its own block, so
/// workers don't contend for a counter.
fn fresh_epoch() -> u64 {
    const BLOCK: u64 = 1 << 20;
    static BLOCKS: AtomicU64 = AtomicU64::new(1);
    thread_local! {
        static NEXT: Cell<(u64, u64)> = const { Cell::new((0, 0)) };
    }
    NEXT.with(|next| {
        let (mut epoch, mut end) = next.get();
        if epoch == end {
            epoch = BLOCKS.fetch_add(1, Ordering::Relaxed) * BLOCK;
            end = epoch + BLOCK;
        }
        next.set((epoch + 1, end));
        epoch
    })
}

/// A state as evaluation sees it.
#[derive(Clone, Copy)]
pub enum StateRef<'s> {
    /// No state: a constant expression.
    None,
    Full(&'s [Value]),
    /// A state being built, whose unassigned variables are `None`.
    Partial(&'s [Option<Value>]),
}

/// The states an expression is evaluated in: unprimed variables read `cur`, primed ones `next`.
#[derive(Clone, Copy)]
pub struct Cx<'s> {
    pub cur: StateRef<'s>,
    pub next: StateRef<'s>,
    /// Names the states for memos, unless one is being built.
    key: Option<StatesKey>,
    /// Names the current state for memos of what reads only it, unless it is being built.
    cur_key: Option<StatesKey>,
}

impl StatesKey {
    /// A key for states no other key names.
    pub fn fresh() -> StatesKey {
        StatesKey { epoch: fresh_epoch(), primed: false }
    }
}

impl<'s> Cx<'s> {
    pub const CONSTANT: Cx<'static> = Cx {
        cur: StateRef::None,
        next: StateRef::None,
        key: Some(StatesKey { epoch: 0, primed: false }),
        cur_key: Some(StatesKey { epoch: 0, primed: false }),
    };

    pub fn state(state: &'s [Value]) -> Cx<'s> {
        Cx::complete(StateRef::Full(state), StateRef::None)
    }

    pub fn step(cur: &'s [Value], next: &'s [Value]) -> Cx<'s> {
        Cx::complete(StateRef::Full(cur), StateRef::Full(next))
    }

    fn complete(cur: StateRef<'s>, next: StateRef<'s>) -> Cx<'s> {
        let key = Some(StatesKey::fresh());
        Cx { cur, next, key, cur_key: key }
    }

    /// While a state is built: its unassigned variables change between uses, so only what
    /// reads the current state alone is remembered, under `cur_key`.
    pub fn building(cur: StateRef<'s>, next: StateRef<'s>, cur_key: Option<StatesKey>) -> Cx<'s> {
        Cx { cur, next, key: None, cur_key }
    }

    /// The identity of the states, if neither is being built.
    pub fn key(&self) -> Option<StatesKey> {
        self.key
    }

    /// The identity of the current state, if it isn't being built.
    pub fn cur_key(&self) -> Option<StatesKey> {
        self.cur_key
    }

    /// Whether a value remembered under `key` holds here. A key names complete states, or a
    /// current state whose successors are being found, and no two pairs of states share one.
    pub fn names(&self, key: StatesKey) -> bool {
        self.key == Some(key) || self.cur_key == Some(key)
    }

    /// Where to remember a value computed here, given whether computing it read the state
    /// being built: under the states, or under the current state if it read only that.
    pub fn remember_under(&self, read_next: bool) -> Option<StatesKey> {
        self.key.or(if read_next { None } else { self.cur_key })
    }

    /// Inside `e'`: unprimed variables read the next state, and there is no state after it.
    pub fn primed(self) -> Option<Cx<'s>> {
        match self.next {
            StateRef::None => None,
            next => {
                let key = self.key.map(|key| StatesKey { primed: true, ..key });
                Some(Cx { cur: next, next: StateRef::None, key, cur_key: key })
            }
        }
    }
}
