//! Spock's engine (RFD0004): it compiles a checked model, a [`spock_ir::Program`], to
//! register bytecode over machine words, and checks it breadth first on every core, with one
//! lock-free set of the states seen so far.

pub mod hash;
pub mod report;
pub mod seen;
pub(crate) mod store;
pub mod word;

pub(crate) mod code;
pub(crate) mod compile;
pub(crate) mod hoist;
pub(crate) mod layout;
pub(crate) mod live;
pub(crate) mod order;
pub(crate) mod properties;
pub(crate) mod rt;
pub(crate) mod search;
pub(crate) mod split;
pub(crate) mod symmetry;
pub mod trace;
pub(crate) mod types;
pub(crate) mod vm;

pub use report::{Ending, Options, Outcome, Report, State, Value};
pub use search::Seed;

/// Checks `program` on `options.workers` cores. Everything the engine can't do, from a
/// construct it doesn't compile yet to an error while checking, is an [`Outcome::Error`].
pub fn check(program: &spock_ir::Program, options: &Options) -> Report {
    search::check(program, options)
}

/// Evaluates `program`'s constants, assumptions, and initial states (checking `TypeOK`,
/// invariants, and state constraints on every initial state with full TLC parity), returning
/// either a finished [`Report`] or the decoded constants and initial frontier states for an
/// alternate backend (such as `spock_gpu`).
pub fn seed(program: &spock_ir::Program, options: &Options) -> Seed {
    search::seed(program, options)
}

/// Checks a trace of a system's run against `program`'s model (RFD0008): whether some
/// behavior of the model matches every event of `trace`, and if none does, the first event no
/// behavior explains and why. Everything that stops the check before it has an answer is a
/// [`trace::Outcome::Error`].
pub fn validate(
    program: &spock_ir::Program,
    trace: &spock_ir::Trace,
    options: &trace::Options,
) -> trace::Report {
    crate::trace::validate(program, trace, options)
}
