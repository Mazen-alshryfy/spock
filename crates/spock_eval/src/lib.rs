//! Loads a spec and its model, and evaluates them: spock's reference interpreter (RFD0001).
//!
//! Loading parses the spec's modules, resolves every name and lowers the definitions the model
//! uses to the IR ([`ir`]). The interpreter ([`eval`]) evaluates IR over canonical values
//! ([`value`]), and the enumerator ([`enumerate`]) finds initial states and successors the way
//! TLC does, so the explorer's counts can be compared with TLC's.

mod builtins;
pub mod enumerate;
pub mod env;
pub mod error;
pub mod eval;
pub mod import;
pub mod ir;
pub mod level;
pub mod lower;
pub mod model;
pub mod value;

pub use env::{Cx, Env};
pub use error::{EvalError, LoadError, LoadErrorKind};
pub use eval::Interp;
pub use model::{Check, Model};
pub use value::Value;
