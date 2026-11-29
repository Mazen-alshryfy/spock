//! Spans, and errors that point into the source.

use std::fmt::Write as _;

/// A byte range of the source.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Span {
    pub lo: u32,
    pub hi: u32,
}

impl Span {
    pub fn new(lo: usize, hi: usize) -> Span {
        Span { lo: lo as u32, hi: hi as u32 }
    }

    /// From the start of `self` to the end of `other`.
    pub fn to(self, other: Span) -> Span {
        Span { lo: self.lo.min(other.lo), hi: self.hi.max(other.hi) }
    }
}

/// An error at a place in the source, with notes at other places.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub message: String,
    pub span: Span,
    pub notes: Vec<(Span, String)>,
    /// The path of the file the spans point into, if the error says: a file can use another,
    /// and the error may be in either. Without one, the spans point into the file checked.
    pub file: Option<String>,
}

impl Diagnostic {
    pub fn new(span: Span, message: impl Into<String>) -> Diagnostic {
        Diagnostic { message: message.into(), span, notes: Vec::new(), file: None }
    }

    /// The error, in the file at `path` unless it says another already.
    pub fn in_file(mut self, path: &str) -> Diagnostic {
        if self.file.is_none() {
            self.file = Some(path.to_owned());
        }
        self
    }

    pub fn note(mut self, span: Span, note: impl Into<String>) -> Diagnostic {
        self.notes.push((span, note.into()));
        self
    }

    /// The error as a compiler prints it:
    ///
    /// ```text
    /// error: expected `;`, found `let`
    ///  --> spec.spock:3:5
    ///   |
    /// 3 |     let x = 1
    ///   |     ^^^
    /// ```
    pub fn render(&self, path: &str, source: &str) -> String {
        let mut out = format!("error: {}\n", self.message);
        snippet(&mut out, path, source, self.span, None);
        for (span, note) in &self.notes {
            snippet(&mut out, path, source, *span, Some(note));
        }
        out
    }
}

impl std::fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for Diagnostic {}

/// The 1-based line and column of byte `offset`.
pub fn line_col(source: &str, offset: u32) -> (usize, usize) {
    let offset = (offset as usize).min(source.len());
    let before = &source[..offset];
    let line = before.matches('\n').count() + 1;
    let col = before.rfind('\n').map_or(offset, |nl| offset - nl - 1) + 1;
    (line, col)
}

fn snippet(out: &mut String, path: &str, source: &str, span: Span, note: Option<&str>) {
    let (line, col) = line_col(source, span.lo);
    let text = source.lines().nth(line - 1).unwrap_or("");
    let gutter = line.to_string().len();
    let pad = " ".repeat(gutter);
    let width = (span.hi.saturating_sub(span.lo) as usize)
        .clamp(1, text.len().saturating_sub(col - 1).max(1));
    let _ = writeln!(out, "{pad}--> {path}:{line}:{col}");
    let _ = writeln!(out, "{pad} |");
    let _ = writeln!(out, "{line} | {text}");
    let marks = "^".repeat(width);
    match note {
        Some(note) => {
            let _ = writeln!(out, "{pad} | {}{marks} {note}", " ".repeat(col - 1));
        }
        None => {
            let _ = writeln!(out, "{pad} | {}{marks}", " ".repeat(col - 1));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn renders_like_a_compiler() {
        let source = "struct S {\n    x: Int\n    y: Int\n}\n";
        let lo = source.find("y:").unwrap();
        let d = Diagnostic::new(Span::new(lo, lo + 1), "expected `,` or `}`, found `y`");
        assert_eq!(
            d.render("s.spock", source),
            "error: expected `,` or `}`, found `y`\n --> s.spock:3:5\n  |\n3 |     y: Int\n  |     ^\n"
        );
    }
}
