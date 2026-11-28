//! `.spock` source to tokens (RFD0003, Lexical structure).
//!
//! Newlines are not tokens: each token records whether a newline came before it, and the parser
//! decides where that ends an item. Nothing depends on a column.

use crate::{parser::OPERATOR_SYMBOLS, span::Span};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Tok {
    Ident(String),
    /// A name in backticks, which may be a keyword: `` `next` ``.
    Escaped(String),
    /// A TLA+ operator in backticks, by its canonical spelling: `` `\prec` ``.
    Symbol(&'static str),
    Number(i64),
    String(String),
    Keyword(&'static str),
    Punct(&'static str),
    Eof,
}

#[derive(Debug, Clone)]
pub struct Token {
    pub tok: Tok,
    pub span: Span,
    /// A newline comes between the previous token and this one.
    pub newline_before: bool,
    /// Whitespace or a comment comes between the previous token and this one.
    pub space_before: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LexError {
    pub message: String,
    pub span: Span,
}

pub const KEYWORDS: &[&str] = &[
    "module",
    "extends",
    "const",
    "var",
    "type",
    "def",
    "action",
    "init",
    "next",
    "invariant",
    "property",
    "assume",
    "theorem",
    "instance",
    "local",
    "recursive",
    "model",
    "all",
    "any",
    "choose",
    "if",
    "then",
    "else",
    "case",
    "other",
    "let",
    "in",
    "not",
    "and",
    "or",
    "with",
    "for",
    "lambda",
    "true",
    "false",
    "unchanged",
    "enabled",
    "always",
    "eventually",
    "domain",
    "union",
    "subseteq",
    "supseteq",
    "times",
    "Set",
];

/// Punctuation and operators, longest first so the longest match wins.
const PUNCTS: &[&str] = &[
    "-+->", "<=>", "<<", ">>", "==", "!=", "<=", ">=", "=>", "~>", "->", "..", "++", "@@", ":>",
    "::", "(", ")", "[", "]", "{", "}", ",", ":", ".", "'", "!", "@", "=", "<", ">", "|", "&",
    "\\", "+", "-", "*", "/", "%", "^", "_",
];

/// Whether `text` is a name as written without backticks: letters, digits and `_`, with a letter.
pub fn is_plain_name(text: &str) -> bool {
    !text.is_empty()
        && text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && text.bytes().any(|b| b.is_ascii_alphabetic())
        && !KEYWORDS.contains(&text)
        && !text.starts_with("WF_")
        && !text.starts_with("SF_")
}

pub fn lex(source: &str) -> Result<Vec<Token>, LexError> {
    let bytes = source.as_bytes();
    let mut tokens: Vec<Token> = Vec::new();
    let mut i = 0;
    let mut newline = false;
    let mut space = false;
    let error = |message: String, start: usize, end: usize| {
        Err(LexError { message, span: Span::new(start, end) })
    };
    while i < bytes.len() {
        let c = bytes[i];
        let start = i;
        // `[A]_v` and `<<A>>_v`: a `_` right after the bracket is the subscript's.
        let after_bracket =
            !space && tokens.last().is_some_and(|t| matches!(t.tok, Tok::Punct("]" | ">>")));
        let mut push = |tok: Tok, end: usize, newline: &mut bool, space: &mut bool| {
            tokens.push(Token {
                tok,
                span: Span::new(start, end),
                newline_before: *newline,
                space_before: *space,
            });
            *newline = false;
            *space = false;
        };
        match c {
            b'\n' => {
                newline = true;
                space = true;
                i += 1;
            }
            b' ' | b'\t' | b'\r' => {
                space = true;
                i += 1;
            }
            b'/' if bytes.get(i + 1) == Some(&b'/') => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
                space = true;
            }
            b'/' if bytes.get(i + 1) == Some(&b'*') => {
                let mut depth = 0;
                while i < bytes.len() {
                    if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'*') {
                        depth += 1;
                        i += 2;
                    } else if bytes[i] == b'*' && bytes.get(i + 1) == Some(&b'/') {
                        depth -= 1;
                        i += 2;
                        if depth == 0 {
                            break;
                        }
                    } else {
                        if bytes[i] == b'\n' {
                            newline = true;
                        }
                        i += 1;
                    }
                }
                if depth != 0 {
                    return error("comment not closed".into(), start, i);
                }
                space = true;
            }
            b'"' => {
                i += 1;
                let mut text = String::new();
                loop {
                    let Some(ch) = source[i..].chars().next() else {
                        return error("string not closed".into(), start, i);
                    };
                    i += ch.len_utf8();
                    match ch {
                        '"' => break,
                        '\n' => return error("string not closed on its line".into(), start, i),
                        '\\' => {
                            let escaped = source[i..].chars().next().unwrap_or('\0');
                            i += escaped.len_utf8();
                            text.push(match escaped {
                                'n' => '\n',
                                't' => '\t',
                                'r' => '\r',
                                'f' => '\x0c',
                                other => other,
                            });
                        }
                        other => text.push(other),
                    }
                }
                push(Tok::String(text), i, &mut newline, &mut space);
            }
            b'`' => {
                let Some(len) = source[i + 1..].find(['`', '\n']) else {
                    return error("backtick not closed".into(), start, bytes.len());
                };
                let text = &source[i + 1..i + 1 + len];
                i += len + 2;
                if bytes.get(i - 1) != Some(&b'`') {
                    return error("backtick not closed on its line".into(), start, i);
                }
                let tok = if text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                    && !text.is_empty()
                {
                    Tok::Escaped(text.to_string())
                } else if let Some(symbol) = OPERATOR_SYMBOLS.iter().find(|s| **s == text) {
                    Tok::Symbol(symbol)
                } else {
                    return error(format!("`{text}` is not a name or a TLA+ operator"), start, i);
                };
                push(tok, i, &mut newline, &mut space);
            }
            c if c.is_ascii_alphanumeric() || c == b'_' => {
                if c == b'_' && (after_bracket || !word_char(bytes.get(i + 1).copied())) {
                    i += 1;
                    push(Tok::Punct("_"), i, &mut newline, &mut space);
                    continue;
                }
                let mut end = i;
                while end < bytes.len() && word_char(Some(bytes[end])) {
                    end += 1;
                }
                let word = &source[i..end];
                if word.starts_with("WF_") || word.starts_with("SF_") {
                    i += 3;
                    let keyword = if word.starts_with('W') { "WF_" } else { "SF_" };
                    push(Tok::Keyword(keyword), i, &mut newline, &mut space);
                    continue;
                }
                i = end;
                let tok = if word.bytes().all(|b| b.is_ascii_digit()) {
                    match word.parse() {
                        Ok(n) => Tok::Number(n),
                        Err(_) => return error(format!("number `{word}` is too large"), start, i),
                    }
                } else if let Some(keyword) = KEYWORDS.iter().find(|k| **k == word) {
                    Tok::Keyword(keyword)
                } else {
                    Tok::Ident(word.to_string())
                };
                push(tok, i, &mut newline, &mut space);
            }
            _ => {
                let Some(punct) = PUNCTS.iter().find(|p| source[i..].starts_with(**p)) else {
                    let ch = source[i..].chars().next().unwrap_or('\0');
                    return error(format!("unexpected character `{ch}`"), start, i + 1);
                };
                i += punct.len();
                push(Tok::Punct(punct), i, &mut newline, &mut space);
            }
        }
    }
    tokens.push(Token {
        tok: Tok::Eof,
        span: Span::new(bytes.len(), bytes.len()),
        newline_before: true,
        space_before: true,
    });
    Ok(tokens)
}

fn word_char(b: Option<u8>) -> bool {
    b.is_some_and(|b| b.is_ascii_alphanumeric() || b == b'_')
}

#[cfg(test)]
mod tests {
    use super::*;

    fn toks(source: &str) -> Vec<Tok> {
        lex(source).unwrap().into_iter().map(|t| t.tok).collect()
    }

    #[test]
    fn names_keywords_and_escapes() {
        assert_eq!(
            toks("next `next` 1aMessage 12 `\\prec`"),
            [
                Tok::Keyword("next"),
                Tok::Escaped("next".into()),
                Tok::Ident("1aMessage".into()),
                Tok::Number(12),
                Tok::Symbol("\\prec"),
                Tok::Eof
            ]
        );
    }

    #[test]
    fn subscripts_and_fairness() {
        assert_eq!(
            toks("[A]_vars WF_vars(A) F(_, _x)"),
            [
                Tok::Punct("["),
                Tok::Ident("A".into()),
                Tok::Punct("]"),
                Tok::Punct("_"),
                Tok::Ident("vars".into()),
                Tok::Keyword("WF_"),
                Tok::Ident("vars".into()),
                Tok::Punct("("),
                Tok::Ident("A".into()),
                Tok::Punct(")"),
                Tok::Ident("F".into()),
                Tok::Punct("("),
                Tok::Punct("_"),
                Tok::Punct(","),
                Tok::Ident("_x".into()),
                Tok::Punct(")"),
                Tok::Eof
            ]
        );
    }

    #[test]
    fn comments_and_newlines() {
        let tokens = lex("a // one\n/* two\n /* nested */ */ b").unwrap();
        assert_eq!(tokens[1].tok, Tok::Ident("b".into()));
        assert!(tokens[1].newline_before);
        assert!(!tokens[0].newline_before);
    }
}
