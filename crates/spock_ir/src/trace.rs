//! A trace of a system's run, as the front end reads it, for the engine to check against the
//! model: does some behavior of the spec match it? (RFD0008)

use serde::{Deserialize, Serialize};

use crate::{ActionId, Value};

/// What a trace saw of a value. What it leaves out is unknown: any value matches it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Seen {
    /// Nothing: any value.
    Unknown,
    /// All of it.
    Is(Value),
    /// A struct's fields, the state's too, or a tuple's components, in order: `s.f = v`,
    /// `t.0 = v`.
    Fields(Vec<Seen>),
    /// Some keys of a map, each once: `pc[a] = Done`. A key not listed is unknown, there or
    /// not.
    Keys(Vec<(Value, Seen)>),
    /// Some positions of a sequence, counted from 0, each once: `log[2] = v`. A position not
    /// listed is unknown, and so is the length beyond the largest listed.
    Items(Vec<(u32, Seen)>),
}

/// One state of a trace: what the system saw after one step of its run, or of its start.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Event {
    /// The action the trace names, and what it saw of each argument after `self`. None: any
    /// step of `next`, or a stutter; for the first event, any initial state. The first event
    /// names the model's `init` or nothing.
    pub action: Option<(ActionId, Vec<Seen>)>,
    /// What it saw of the state: [`Seen::Fields`] of the state struct, or [`Seen::Unknown`].
    pub state: Seen,
    /// The 1-based line of the trace the event starts at, for errors.
    pub line: u32,
}

/// A trace: the first event is the initial state, and each later one a step.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Trace {
    pub events: Vec<Event>,
}
