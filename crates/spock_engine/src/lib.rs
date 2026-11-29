//! Spock's compiled engine (RFD0004): every value is a machine word, a state is a few words,
//! and every worker shares one lock-free set of the states seen so far.

pub(crate) mod code;
pub mod compile;
pub(crate) mod convert;
pub mod hash;
pub(crate) mod order;
pub(crate) mod rt;
#[cfg(test)]
mod rt_tests;
pub mod search;
pub mod seen;
pub(crate) mod store;
pub(crate) mod vm;
pub mod word;

pub use compile::Unsupported;
pub use search::check;
