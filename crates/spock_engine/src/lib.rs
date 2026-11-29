//! Spock's engine (RFD0004): values as machine words, a lock-free seen set shared by every
//! core, and a register VM that runs compiled models.
//!
//! The compiler from spock's typed IR is being written. Until it lands, the runtime has no
//! caller outside its tests, so dead code is allowed here.
#![allow(dead_code)]

pub mod hash;
pub mod report;
pub mod seen;
pub(crate) mod store;
pub mod word;

pub(crate) mod code;
pub(crate) mod order;
pub(crate) mod rt;
pub(crate) mod search;
pub(crate) mod vm;

pub use report::{Options, Outcome, Report, State, Unsupported};
