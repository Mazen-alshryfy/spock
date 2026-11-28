//! The syntax spock reads: TLA+ modules and TLC model configurations.

pub mod ast;
pub mod cfg;
pub mod lexer;
pub mod parser;
pub mod span;

pub use cfg::{CfgError, CfgValue, Config, ConstantBinding, ConstantRhs, parse_config};
pub use parser::{ParseError, parse_expr, parse_module};
pub use span::{LineIndex, Position, Span};
