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
pub(crate) mod types;
pub(crate) mod vm;

pub use report::{Ending, Options, Outcome, Report, State, Value};

/// Checks `program` on `options.workers` cores. Everything the engine can't do, from a
/// construct it doesn't compile yet to an error while checking, is an [`Outcome::Error`].
pub fn check(program: &spock_ir::Program, options: &Options) -> Report {
    search::check(program, options)
}
