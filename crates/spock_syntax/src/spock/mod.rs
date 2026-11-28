//! The `.spock` syntax (RFD0003): a lexer, a parser to the tree TLA+ parses to, and a printer
//! from that tree.

pub mod lexer;
pub mod parser;
pub mod print;

pub use parser::{parse_spock, parse_spock_expr, typify};
pub use print::{print_model, print_spock, print_spock_expr, print_spock_type};
