//! Names, types and lowering (RFD0001): from a parsed `.spock` file and one of its models to
//! a [`spock_ir::Program`] the engine compiles.
//!
//! The checker computes each expression's type from its parts, and checks it against the
//! type its position declares. Nothing is inferred: there are no type variables, and an
//! empty literal (`{}`, `[]`, `None`) needs a position that says its type.

mod lower;
mod order;

use spock_syntax::{Diagnostic, ast};

pub use lower::lower;

/// The names of the file's models, in order.
pub fn models(file: &ast::File) -> Vec<String> {
    file.items
        .iter()
        .filter_map(|item| match item {
            ast::Item::Model(m) => Some(m.name.text.clone()),
            _ => None,
        })
        .collect()
}

/// Parses `source` and lowers `model` (or its only model) to a program.
pub fn load(
    path: &str,
    source: &str,
    model: Option<&str>,
) -> Result<spock_ir::Program, Diagnostic> {
    let file = spock_syntax::parse(source)?;
    lower(&file, path, model)
}
