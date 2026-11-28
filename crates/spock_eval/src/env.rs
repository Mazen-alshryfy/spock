//! What evaluation binds names to, and the states it reads.
//!
//! Operator arguments are passed by name, as TLC's lazy values are: a parameter is bound to
//! its argument and the caller's environment, and evaluated where it is used, in the states of
//! that use. That is what `Op(x)'` means, and it keeps an argument the operator never uses
//! from failing. Thunks aren't memoized: while states are enumerated, the partial state they
//! read changes between uses.

use std::{
    collections::HashMap,
    sync::{Arc, Mutex},
};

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
    pub fn get(&self, states: StatesKey, x: &Value) -> Option<Value> {
        if self.states == Some(states) { self.values.get(x).cloned() } else { None }
    }

    pub fn insert(&mut self, states: StatesKey, x: Value, v: Value) {
        if self.states != Some(states) {
            self.states = Some(states);
            self.values.clear();
        }
        self.values.insert(x, v);
    }
}

/// Which states an evaluation reads, by identity: the address and length of each.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StatesKey([usize; 4]);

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
}

impl<'s> Cx<'s> {
    pub const CONSTANT: Cx<'static> = Cx { cur: StateRef::None, next: StateRef::None };

    pub fn state(state: &'s [Value]) -> Cx<'s> {
        Cx { cur: StateRef::Full(state), next: StateRef::None }
    }

    pub fn step(cur: &'s [Value], next: &'s [Value]) -> Cx<'s> {
        Cx { cur: StateRef::Full(cur), next: StateRef::Full(next) }
    }

    /// The identity of the states, if neither is being built: while a state is built, the
    /// same addresses hold different values over time.
    pub fn key(&self) -> Option<StatesKey> {
        let part = |state: StateRef| match state {
            StateRef::None => Some((0, 0)),
            StateRef::Full(s) => Some((s.as_ptr() as usize, s.len())),
            StateRef::Partial(_) => None,
        };
        let (cur, cur_len) = part(self.cur)?;
        let (next, next_len) = part(self.next)?;
        Some(StatesKey([cur, cur_len, next, next_len]))
    }

    /// Inside `e'`: unprimed variables read the next state, and there is no state after it.
    pub fn primed(self) -> Option<Cx<'s>> {
        match self.next {
            StateRef::None => None,
            next => Some(Cx { cur: next, next: StateRef::None }),
        }
    }
}
