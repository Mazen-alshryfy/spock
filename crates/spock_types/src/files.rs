//! The files a check reads (RFD0005): the file checked, and the files it uses, directly or
//! through other files, each read and parsed once.

use std::path::Path;

use spock_syntax::{Diagnostic, ast};

/// A used file, parsed.
pub(crate) struct Source {
    /// The path, as `use` found it: the using file's directory and the file's name.
    pub path: String,
    pub file: ast::File,
}

/// The `use` items of a file, in order.
pub(crate) fn uses(file: &ast::File) -> impl Iterator<Item = &ast::UseItem> {
    file.items.iter().filter_map(|item| match item {
        ast::Item::Use(u) => Some(u),
        _ => None,
    })
}

/// Where `use` finds the file it names: `name.spock` in the directory of the using file.
pub(crate) fn used_path(from: &str, u: &ast::UseItem) -> String {
    let name = format!("{}.spock", u.file.text);
    match Path::new(from).parent() {
        Some(dir) if !dir.as_os_str().is_empty() => dir.join(name).to_string_lossy().into_owned(),
        _ => name,
    }
}

/// Reads and parses every file `file`, at `path`, uses, directly or through the files it
/// uses. A file that uses itself, directly or through others, is an error.
pub(crate) fn read_used(file: &ast::File, path: &str) -> Result<Vec<Source>, Diagnostic> {
    let mut sources = Vec::new();
    let mut chain = vec![path.to_owned()];
    read_uses(file, path, &mut chain, &mut sources)?;
    Ok(sources)
}

#[cfg_attr(target_arch = "wasm32", allow(clippy::ptr_arg))]
fn read_uses(
    file: &ast::File,
    path: &str,
    chain: &mut Vec<String>,
    sources: &mut Vec<Source>,
) -> Result<(), Diagnostic> {
    for u in uses(file) {
        let used = used_path(path, u);
        if let Some(at) = chain.iter().position(|p| *p == used) {
            let mut cycle: Vec<&str> = chain[at..].iter().map(String::as_str).collect();
            cycle.push(&used);
            return Err(Diagnostic::new(
                u.file.span,
                format!("{used} uses itself: {}", cycle.join(" uses ")),
            )
            .in_file(path));
        }
        if sources.iter().any(|s: &Source| s.path == used) {
            continue;
        }
        #[cfg(target_arch = "wasm32")]
        {
            return Err(Diagnostic::new(
                u.file.span,
                format!("can't read {used}: the wasm build checks only the file it is given"),
            )
            .in_file(path));
        }
        #[cfg(not(target_arch = "wasm32"))]
        {
            let text = std::fs::read_to_string(&used).map_err(|e| {
                Diagnostic::new(u.file.span, format!("can't read {used}: {e}")).in_file(path)
            })?;
            let parsed = spock_syntax::parse(&text).map_err(|d| d.in_file(&used))?;
            chain.push(used.clone());
            read_uses(&parsed, &used, chain, sources)?;
            chain.pop();
            sources.push(Source { path: used, file: parsed });
        }
    }
    Ok(())
}
