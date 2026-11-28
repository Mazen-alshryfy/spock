//! Comparing trees without their spans: a tree printed and parsed back has spans of its own.

/// `tree`'s `Debug` rendering with every span blanked, so two trees that differ only in where
/// they were written render the same.
pub fn without_spans(tree: &impl std::fmt::Debug) -> String {
    let debug = format!("{tree:?}");
    let mut out = String::with_capacity(debug.len());
    let mut rest = debug.as_str();
    while let Some(at) = rest.find("Span { start: ") {
        out.push_str(&rest[..at]);
        let after = &rest[at..];
        let end = after.find('}').map_or(after.len(), |i| i + 1);
        out.push('_');
        rest = &after[end..];
    }
    out.push_str(rest);
    out
}
