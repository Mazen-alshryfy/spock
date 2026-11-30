//! Names, types and lowering (RFD0001): from a parsed `.spock` file and one of its models to
//! a [`spock_ir::Program`] the engine compiles.
//!
//! The checker computes each expression's type from its parts, and checks it against the
//! type its position declares. Nothing is inferred: there are no type variables, and an
//! empty literal (`{}`, `[]`, `None`) needs a position that says its type.
//!
//! [`trace()`] reads a trace of a system's run, typed against a program's model, for the engine
//! to check (RFD0008).

mod files;
mod lower;
mod order;
mod trace;

use spock_syntax::{Diagnostic, ast};

pub use lower::lower;
pub use trace::trace;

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

/// Parses `source` and lowers `model` (or its only model) to a program, or gives the first
/// error, in the order the file is written.
pub fn load(
    path: &str,
    source: &str,
    model: Option<&str>,
) -> Result<spock_ir::Program, Diagnostic> {
    load_all(path, source, model).map_err(|mut errors| errors.remove(0))
}

/// Parses `source` and lowers `model` (or its only model) to a program, or gives the errors
/// lowering finds, in the order the file is written: one for each constant, function and
/// action with an error in its value or body. A parse error stops at the first.
pub fn load_all(
    path: &str,
    source: &str,
    model: Option<&str>,
) -> Result<spock_ir::Program, Vec<Diagnostic>> {
    let file = spock_syntax::parse(source).map_err(|d| vec![d])?;
    lower(&file, path, model)
}
