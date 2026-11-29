//! What a check reports, and how it is asked for: the search's answer in TLC's terms, which
//! the external oracle compares with TLC's (RFD0004).

use std::time::Duration;

/// A state in a trace: each variable's value, printed, in the program's variable order.
pub type State = Vec<String>;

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
    /// A property's initial predicate or an action property is violated.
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
    /// TLC's exit code for the outcome.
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

/// Why the engine can't check a model: what it uses that the compiler doesn't support yet.
#[derive(Debug, Clone)]
pub struct Unsupported(pub String);

impl std::fmt::Display for Unsupported {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
