//! Tokens of a `.spock` file (RFD0001, Lexical structure).

use crate::{Diagnostic, Span};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tok {
    Ident(String),
    Int(i64),
    Keyword(Keyword),
    Punct(Punct),
    Eof,
}

macro_rules! keywords {
    ($($variant:ident = $text:literal),* $(,)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum Keyword { $($variant),* }

        impl Keyword {
            pub fn text(self) -> &'static str {
                match self { $(Keyword::$variant => $text),* }
            }

            fn from_text(text: &str) -> Option<Keyword> {
                match text { $($text => Some(Keyword::$variant),)* _ => None }
            }
        }
    };
}

keywords! {
    Action = "action",
    All = "all",
    Any = "any",
    Choose = "choose",
    Const = "const",
    Else = "else",
    False = "false",
    Fn = "fn",
    For = "for",
    If = "if",
    Impl = "impl",
    In = "in",
    Let = "let",
    Match = "match",
    Model = "model",
    Require = "require",
    SelfValue = "self",
    Struct = "struct",
    True = "true",
    Type = "type",
    With = "with",
}

macro_rules! puncts {
    ($($variant:ident = $text:literal),* $(,)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum Punct { $($variant),* }

        impl Punct {
            pub fn text(self) -> &'static str {
                match self { $(Punct::$variant => $text),* }
            }
        }

        /// Every punctuation, longest first, so the lexer takes the longest match.
        const PUNCTS: &[(&str, Punct)] = &{
            let mut all = [$(($text, Punct::$variant)),*];
            // Sort by length, longest first (a const-friendly insertion sort).
            let mut i = 1;
            while i < all.len() {
                let mut j = i;
                while j > 0 && all[j - 1].0.len() < all[j].0.len() {
                    let t = all[j - 1];
                    all[j - 1] = all[j];
                    all[j] = t;
                    j -= 1;
                }
                i += 1;
            }
            all
        };
    };
}

puncts! {
    LBrace = "{",
    RBrace = "}",
    LParen = "(",
    RParen = ")",
    LBracket = "[",
    RBracket = "]",
    Lt = "<",
    Gt = ">",
    Comma = ",",
    Semi = ";",
    Colon = ":",
    ColonColon = "::",
    Dot = ".",
    DotDot = "..",
    DotDotEq = "..=",
    Arrow = "->",
    FatArrow = "=>",
    Implies = "==>",
    EqEq = "==",
    Ne = "!=",
    Le = "<=",
    Ge = ">=",
    Eq = "=",
    Bang = "!",
    AndAnd = "&&",
    OrOr = "||",
    Pipe = "|",
    Amp = "&",
    Plus = "+",
    PlusPlus = "++",
    Minus = "-",
    Star = "*",
    Slash = "/",
    Percent = "%",
    Underscore = "_",
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub tok: Tok,
    pub span: Span,
}

/// The tokens of `source`, ending with [`Tok::Eof`].
pub fn lex(source: &str) -> Result<Vec<Token>, Diagnostic> {
    let bytes = source.as_bytes();
    let mut tokens = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let c = bytes[i];
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if source[i..].starts_with("//") {
            i = source[i..].find('\n').map_or(bytes.len(), |n| i + n);
            continue;
        }
        if source[i..].starts_with("/*") {
            let start = i;
            let mut depth = 0;
            loop {
                if i >= bytes.len() {
                    return Err(Diagnostic::new(
                        Span::new(start, start + 2),
                        "this comment never ends",
                    ));
                }
                if source[i..].starts_with("/*") {
                    depth += 1;
                    i += 2;
                } else if source[i..].starts_with("*/") {
                    depth -= 1;
                    i += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    i += 1;
                }
            }
            continue;
        }
        let start = i;
        if c.is_ascii_alphabetic() || c == b'_' {
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let text = &source[start..i];
            let tok = if text == "_" {
                Tok::Punct(Punct::Underscore)
            } else if let Some(keyword) = Keyword::from_text(text) {
                Tok::Keyword(keyword)
            } else {
                Tok::Ident(text.to_owned())
            };
            tokens.push(Token { tok, span: Span::new(start, i) });
            continue;
        }
        if c.is_ascii_digit() {
            while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                i += 1;
            }
            let span = Span::new(start, i);
            let digits: String = source[start..i].chars().filter(|c| *c != '_').collect();
            let value = digits
                .parse::<i64>()
                .map_err(|_| Diagnostic::new(span, "this integer doesn't fit in 64 bits"))?;
            if i < bytes.len() && (bytes[i].is_ascii_alphabetic() || bytes[i] == b'_') {
                return Err(Diagnostic::new(
                    Span::new(start, i + 1),
                    "a number can't run into a name",
                ));
            }
            tokens.push(Token { tok: Tok::Int(value), span });
            continue;
        }
        let Some((text, punct)) = PUNCTS.iter().find(|(text, _)| source[i..].starts_with(text))
        else {
            let ch = source[i..].chars().next().unwrap_or('?');
            return Err(Diagnostic::new(
                Span::new(i, i + ch.len_utf8()),
                format!("spock has no `{ch}`"),
            ));
        };
        i += text.len();
        tokens.push(Token { tok: Tok::Punct(*punct), span: Span::new(start, i) });
    }
    tokens.push(Token { tok: Tok::Eof, span: Span::new(bytes.len(), bytes.len()) });
    Ok(tokens)
}

impl Tok {
    /// How the token reads in a message: `` `{` ``, `` `all` ``, `the name x`.
    pub fn describe(&self) -> String {
        match self {
            Tok::Ident(name) => format!("`{name}`"),
            Tok::Int(n) => format!("`{n}`"),
            Tok::Keyword(k) => format!("`{}`", k.text()),
            Tok::Punct(p) => format!("`{}`", p.text()),
            Tok::Eof => "the end of the file".to_owned(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn toks(source: &str) -> Vec<Tok> {
        lex(source).unwrap().into_iter().map(|t| t.tok).collect()
    }

    #[test]
    fn longest_punctuation_wins() {
        use Punct::*;
        let got = toks("..= .. ==> == = :: : -> - ++ + <= <");
        let want: Vec<Tok> = [
            DotDotEq, DotDot, Implies, EqEq, Eq, ColonColon, Colon, Arrow, Minus, PlusPlus, Plus,
            Le, Lt,
        ]
        .into_iter()
        .map(Tok::Punct)
        .chain([Tok::Eof])
        .collect();
        assert_eq!(got, want);
    }

    #[test]
    fn comments_nest_and_numbers_have_separators() {
        assert_eq!(
            toks("/* a /* b */ c */ 1_000 // x\nself"),
            vec![Tok::Int(1000), Tok::Keyword(Keyword::SelfValue), Tok::Eof]
        );
    }

    #[test]
    fn errors_point_at_the_problem() {
        assert_eq!(lex("x $ y").unwrap_err().span, Span::new(2, 3));
        assert_eq!(lex("/* open").unwrap_err().message, "this comment never ends");
        assert_eq!(
            lex("99999999999999999999").unwrap_err().message,
            "this integer doesn't fit in 64 bits"
        );
    }
}
