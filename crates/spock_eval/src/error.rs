//! Why evaluating or loading failed.

use std::{fmt, path::PathBuf};

use spock_syntax::{LineIndex, Span};

/// A run-time error: evaluating an expression went wrong, as TLC would report it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvalError {
    pub message: String,
}

impl EvalError {
    pub fn new(message: impl Into<String>) -> Self {
        Self { message: message.into() }
    }

    /// The error, with what was being evaluated when it happened.
    pub fn context(self, what: impl fmt::Display) -> Self {
        Self { message: format!("{}\n  while evaluating {what}", self.message) }
    }
}

impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.message)
    }
}

impl std::error::Error for EvalError {}

pub type Result<T> = std::result::Result<T, EvalError>;

/// Why a spec or its model can't be loaded.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoadError {
    pub kind: LoadErrorKind,
    pub message: String,
    /// Where, when the error is about a place in a file.
    pub at: Option<(PathBuf, Span)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LoadErrorKind {
    /// The spec or its config is wrong: a missing module, an unknown name, a config that
    /// doesn't fit the spec.
    Invalid,
    /// The spec or its config uses something spock doesn't support yet.
    Unsupported,
}

impl LoadError {
    pub fn new(message: impl Into<String>) -> Self {
        Self { kind: LoadErrorKind::Invalid, message: message.into(), at: None }
    }

    pub fn at(message: impl Into<String>, file: PathBuf, span: Span) -> Self {
        Self { kind: LoadErrorKind::Invalid, message: message.into(), at: Some((file, span)) }
    }

    /// `what` isn't supported yet.
    pub fn unsupported(what: impl Into<String>) -> Self {
        Self { kind: LoadErrorKind::Unsupported, message: what.into(), at: None }
    }

    /// This error, about the place `span` in `file` if it isn't about a place yet.
    pub fn or_at(mut self, file: &std::path::Path, span: Span) -> Self {
        self.at.get_or_insert_with(|| (file.to_path_buf(), span));
        self
    }
}

impl fmt::Display for LoadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some((file, span)) = &self.at {
            match std::fs::read_to_string(file) {
                Ok(source) => {
                    let at = LineIndex::new(&source).position(&source, span.start);
                    write!(f, "{}:{at}: ", file.display())?;
                }
                Err(_) => write!(f, "{}: ", file.display())?,
            }
        }
        match self.kind {
            LoadErrorKind::Invalid => write!(f, "{}", self.message),
            LoadErrorKind::Unsupported => write!(f, "spock doesn't support {} yet", self.message),
        }
    }
}

impl std::error::Error for LoadError {}

impl From<EvalError> for LoadError {
    fn from(err: EvalError) -> Self {
        LoadError::new(err.message)
    }
}
