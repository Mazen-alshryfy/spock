//! The syntax spock reads: `.spock` files (RFD0003), and the TLA+ modules and TLC model
//! configurations `spock import` translates. Both syntaxes parse to one tree ([`ast`]).

pub mod ast;
pub mod cfg;
pub mod lexer;
pub mod parser;
pub mod span;
pub mod spans;
pub mod spock;

pub use cfg::{CfgError, CfgValue, Config, ConstantBinding, ConstantRhs, parse_config};
pub use parser::{ParseError, parse_expr, parse_module};
pub use span::{LineIndex, Position, Span};
pub use spock::{parse_spock, print_model, print_spock};
