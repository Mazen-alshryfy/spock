//! What a check reports, and how it is asked for (RFD0004).

use std::time::Duration;

use spock_ir::{ActionId, Program, Span, Ty, Type, TypeDefKind, TypeId};

use crate::{
    order::{data_of, int_of},
    store::Store,
    word::Word,
};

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
    pub elapsed: Duration,
    pub outcome: Outcome,
    /// The model's temporal properties, which the engine doesn't check yet: the outcome is
    /// about the rest of the model.
    pub unchecked: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    /// Every state was explored and nothing was violated.
    Ok,
    /// `trace` is a shortest behavior to the violating state.
    InvariantViolated { name: String, trace: Vec<State> },
    /// A step property is violated by the trace's last step.
    PropertyViolated { name: String, trace: Vec<State> },
    /// The trace's last state has no successor.
    Deadlock { trace: Vec<State> },
    /// Evaluation failed, at `span` if the engine knows where. `trace` leads to the state
    /// being explored, if any.
    Error { message: String, span: Option<Span>, trace: Vec<State> },
}

impl Outcome {
    /// TLC's exit code for the outcome.
    pub fn exit_code(&self) -> i32 {
        match self {
            Outcome::Ok => 0,
            Outcome::Deadlock { .. } => 11,
            Outcome::InvariantViolated { .. } => 12,
            Outcome::PropertyViolated { .. } => 13,
            Outcome::Error { .. } => 150,
        }
    }

    pub fn trace(&self) -> &[State] {
        match self {
            Outcome::Ok => &[],
            Outcome::InvariantViolated { trace, .. }
            | Outcome::PropertyViolated { trace, .. }
            | Outcome::Deadlock { trace }
            | Outcome::Error { trace, .. } => trace,
        }
    }
}

/// A state in a trace, and the action that reached it: the action whose body yielded it,
/// with its arguments after `self`. None for an initial state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct State {
    pub action: Option<ActionId>,
    /// The action's arguments after `self`, in order.
    pub args: Vec<Value>,
    /// The fields of the state struct, in declared order.
    pub fields: Vec<Value>,
}

/// A value, decoded from words, to be printed with the program's names. It mirrors the IR's
/// literals.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Value {
    Bool(bool),
    Int(i64),
    Atom(TypeId, u32),
    /// A struct's fields, in declared order.
    Struct(TypeId, Vec<Value>),
    /// A constructor by index, and its payload.
    Ctor(TypeId, u32, Vec<Value>),
    Tuple(Vec<Value>),
    /// In spock's order.
    Set(Vec<Value>),
    Seq(Vec<Value>),
    /// Sorted by key.
    Map(Vec<(Value, Value)>),
}

/// The value the word `w`, of type `ty`, is.
pub(crate) fn decode(program: &Program, store: &Store, w: Word, ty: Ty) -> Value {
    let all = |words: &[Word], ty: Ty| -> Vec<Value> {
        words.iter().map(|w| decode(program, store, *w, ty)).collect()
    };
    match program.ty(ty) {
        Type::Bool => Value::Bool(w == Word::TRUE),
        Type::Int | Type::Range { .. } => Value::Int(int_of(store, w)),
        Type::Def(id) => match &program.def(*id).kind {
            TypeDefKind::Atoms(_) => Value::Atom(*id, w.index()),
            TypeDefKind::Variant(ctors) => {
                let (ctor, fields) = data_of(store, w);
                let decl = &ctors[ctor.index() as usize];
                let fields = fields.iter().zip(&decl.fields);
                Value::Ctor(
                    *id,
                    ctor.index(),
                    fields.map(|(w, f)| decode(program, store, *w, f.ty)).collect(),
                )
            }
            TypeDefKind::Struct(decl) => {
                let fields = store.words(w).iter().zip(decl);
                Value::Struct(*id, fields.map(|(w, f)| decode(program, store, *w, f.ty)).collect())
            }
        },
        Type::Set(t) => Value::Set(all(store.words(w), *t)),
        Type::Seq(t) => Value::Seq(all(store.words(w), *t)),
        Type::Map(k, v) => Value::Map(
            store
                .words(w)
                .as_chunks::<2>()
                .0
                .iter()
                .map(|p| (decode(program, store, p[0], *k), decode(program, store, p[1], *v)))
                .collect(),
        ),
        Type::Tuple(tys) => Value::Tuple(
            store.words(w).iter().zip(tys).map(|(w, t)| decode(program, store, *w, *t)).collect(),
        ),
    }
}

/// The fields of the state whose words are `words`.
pub(crate) fn decode_fields(program: &Program, store: &Store, words: &[Word]) -> Vec<Value> {
    let fields = program.state_fields().iter().zip(words);
    fields.map(|(f, w)| decode(program, store, *w, f.ty)).collect()
}

/// The initial state whose words are `words`.
pub(crate) fn decode_state(program: &Program, store: &Store, words: &[Word]) -> State {
    State { action: None, args: Vec::new(), fields: decode_fields(program, store, words) }
}
