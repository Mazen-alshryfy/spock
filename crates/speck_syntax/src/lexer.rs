//! TLA+ source to tokens. Every token keeps its line and column: the parser reads aligned
//! `/\` and `\/` lists by column.
//!
//! Text before a module's first `---- MODULE` line and after its closing `====` is not TLA+
//! and is skipped.

use crate::span::Span;

/// What a token is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Tok {
    Ident(String),
    Number(i64),
    String(String),
    /// A reserved word, such as `MODULE`, `LET` or `WF_`.
    Keyword(&'static str),
    /// An operator or punctuation, by its canonical ASCII spelling (`\land` is `/\`).
    Op(&'static str),
    /// Four or more `-`: a separator line, or the start of a module header.
    Dashes,
    /// Four or more `=`: the end of a module.
    End,
    Eof,
}

/// A token, and where it is.
#[derive(Debug, Clone)]
pub struct Token {
    pub tok: Tok,
    pub span: Span,
    /// The line, from 1.
    pub line: u32,
    /// The column, from 0, in characters.
    pub column: u32,
}

/// Why the source isn't TLA+ the lexer knows.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LexError {
    pub message: String,
    pub span: Span,
}

pub const KEYWORDS: &[&str] = &[
    "ACTION",
    "ASSUME",
    "ASSUMPTION",
    "AXIOM",
    "BOOLEAN",
    "BY",
    "CASE",
    "CHOOSE",
    "CONSTANT",
    "CONSTANTS",
    "COROLLARY",
    "DEF",
    "DEFINE",
    "DEFS",
    "DOMAIN",
    "ELSE",
    "ENABLED",
    "EXCEPT",
    "EXTENDS",
    "FALSE",
    "HAVE",
    "HIDE",
    "IF",
    "IN",
    "INSTANCE",
    "LAMBDA",
    "LEMMA",
    "LET",
    "LOCAL",
    "MODULE",
    "NEW",
    "OBVIOUS",
    "OMITTED",
    "ONLY",
    "OTHER",
    "PICK",
    "PROOF",
    "PROPOSITION",
    "PROVE",
    "QED",
    "RECURSIVE",
    "STATE",
    "STRING",
    "SUBSET",
    "SUFFICES",
    "TAKE",
    "TEMPORAL",
    "THEN",
    "THEOREM",
    "TRUE",
    "UNCHANGED",
    "UNION",
    "USE",
    "VARIABLE",
    "VARIABLES",
    "WITH",
    "WITNESS",
];

/// Operators and punctuation spelled with symbols, longest first so the longest match wins.
const SYMBOLS: &[(&str, &str)] = &[
    ("-+->", "-+->"),
    ("(\\X)", "\\otimes"),
    ("(+)", "\\oplus"),
    ("(-)", "\\ominus"),
    ("(.)", "\\odot"),
    ("(/)", "\\oslash"),
    ("<=>", "<=>"),
    ("|->", "|->"),
    ("...", "..."),
    ("::=", "::="),
    ("<<", "<<"),
    (">>", ">>"),
    ("==", "=="),
    ("=>", "=>"),
    ("=<", "<="),
    ("<=", "<="),
    (">=", ">="),
    ("/=", "#"),
    ("/\\", "/\\"),
    ("\\/", "\\/"),
    ("[]", "[]"),
    ("<>", "<>"),
    ("->", "->"),
    ("<-", "<-"),
    ("..", ".."),
    ("::", "::"),
    (":>", ":>"),
    (":=", ":="),
    ("@@", "@@"),
    ("~>", "~>"),
    ("|-", "|-"),
    ("|=", "|="),
    ("-|", "-|"),
    ("=|", "=|"),
    ("^+", "^+"),
    ("^*", "^*"),
    ("^#", "^#"),
    ("^^", "^^"),
    ("!!", "!!"),
    ("<:", "<:"),
    // The prefix minus, by the name a definition gives it: `-. a == 0 - a`.
    ("-.", "-."),
    ("++", "++"),
    ("--", "--"),
    ("**", "**"),
    ("//", "//"),
    ("%%", "%%"),
    ("&&", "&&"),
    ("||", "||"),
    ("##", "##"),
    ("$$", "$$"),
    ("??", "??"),
    ("(", "("),
    (")", ")"),
    ("[", "["),
    ("]", "]"),
    ("{", "{"),
    ("}", "}"),
    (",", ","),
    (":", ":"),
    (".", "."),
    ("'", "'"),
    ("!", "!"),
    ("@", "@"),
    ("=", "="),
    ("#", "#"),
    ("<", "<"),
    (">", ">"),
    ("+", "+"),
    ("-", "-"),
    ("*", "*"),
    ("/", "/"),
    ("~", "~"),
    ("^", "^"),
    ("%", "%"),
    ("&", "&"),
    ("|", "|"),
    ("$", "$"),
    ("?", "?"),
    ("_", "_"),
];

/// Operators spelled `\word`, and their canonical spelling.
const BACKSLASH_WORDS: &[(&str, &str)] = &[
    ("in", "\\in"),
    ("notin", "\\notin"),
    ("cup", "\\cup"),
    ("union", "\\cup"),
    ("cap", "\\cap"),
    ("intersect", "\\cap"),
    ("subseteq", "\\subseteq"),
    ("subset", "\\subset"),
    ("supseteq", "\\supseteq"),
    ("supset", "\\supset"),
    ("land", "/\\"),
    ("lor", "\\/"),
    ("lnot", "~"),
    ("neg", "~"),
    ("equiv", "<=>"),
    ("A", "\\A"),
    ("E", "\\E"),
    ("AA", "\\AA"),
    ("EE", "\\EE"),
    ("X", "\\X"),
    ("times", "\\X"),
    ("o", "\\o"),
    ("circ", "\\o"),
    ("div", "\\div"),
    ("leq", "<="),
    ("geq", ">="),
    ("cdot", "\\cdot"),
    ("prec", "\\prec"),
    ("succ", "\\succ"),
    ("preceq", "\\preceq"),
    ("succeq", "\\succeq"),
    ("sqsubset", "\\sqsubset"),
    ("sqsubseteq", "\\sqsubseteq"),
    ("sqsupset", "\\sqsupset"),
    ("sqsupseteq", "\\sqsupseteq"),
    ("sqcap", "\\sqcap"),
    ("sqcup", "\\sqcup"),
    ("uplus", "\\uplus"),
    ("oplus", "\\oplus"),
    ("ominus", "\\ominus"),
    ("odot", "\\odot"),
    ("otimes", "\\otimes"),
    ("oslash", "\\oslash"),
    ("bullet", "\\bullet"),
    ("star", "\\star"),
    ("bigcirc", "\\bigcirc"),
    ("sim", "\\sim"),
    ("simeq", "\\simeq"),
    ("approx", "\\approx"),
    ("cong", "\\cong"),
    ("asymp", "\\asymp"),
    ("doteq", "\\doteq"),
    ("propto", "\\propto"),
    ("wr", "\\wr"),
    ("ll", "\\ll"),
    ("gg", "\\gg"),
];

/// Unicode symbols TLA+ accepts, and their ASCII spelling.
const UNICODE: &[(char, &str)] = &[
    ('∧', "/\\"),
    ('∨', "\\/"),
    ('¬', "~"),
    ('⇒', "=>"),
    ('⟹', "=>"),
    ('⇔', "<=>"),
    ('≡', "<=>"),
    ('≜', "=="),
    ('≠', "#"),
    ('≤', "<="),
    ('≥', ">="),
    ('∈', "\\in"),
    ('∉', "\\notin"),
    ('⊆', "\\subseteq"),
    ('⊂', "\\subset"),
    ('⊇', "\\supseteq"),
    ('⊃', "\\supset"),
    ('∪', "\\cup"),
    ('∩', "\\cap"),
    ('∀', "\\A"),
    ('∃', "\\E"),
    ('↦', "|->"),
    ('→', "->"),
    ('←', "<-"),
    ('⟨', "<<"),
    ('⟩', ">>"),
    ('□', "[]"),
    ('◇', "<>"),
    ('×', "\\X"),
    ('∘', "\\o"),
    ('′', "'"),
    ('‥', ".."),
    ('÷', "\\div"),
    ('⋅', "\\cdot"),
    ('≺', "\\prec"),
    ('≻', "\\succ"),
    ('⪯', "\\preceq"),
    ('⪰', "\\succeq"),
    ('⊑', "\\sqsubseteq"),
    ('⊒', "\\sqsupseteq"),
    ('⊓', "\\sqcap"),
    ('⊔', "\\sqcup"),
    ('⊕', "\\oplus"),
    ('⊗', "\\otimes"),
    ('↝', "~>"),
    ('⊢', "|-"),
    ('⊨', "|="),
];

/// Lexes the first module in `source`, and any modules nested in it.
pub fn lex(source: &str) -> Result<Vec<Token>, LexError> {
    let Some(start) = module_start(source) else {
        return Err(LexError { message: "no `---- MODULE` line".into(), span: Span::new(0, 0) });
    };
    Lexer::new(source, start).run()
}

/// The offset of the first line that starts a module: four or more `-`, then `MODULE`.
fn module_start(source: &str) -> Option<usize> {
    let mut offset = 0;
    for line in source.split_inclusive('\n') {
        let trimmed = line.trim_start();
        let indent = line.len() - trimmed.len();
        let dashes = trimmed.len() - trimmed.trim_start_matches('-').len();
        if dashes >= 4 && trimmed[dashes..].trim_start().starts_with("MODULE") {
            return Some(offset + indent);
        }
        offset += line.len();
    }
    None
}

struct Lexer<'a> {
    source: &'a str,
    bytes: &'a [u8],
    pos: usize,
    line: u32,
    line_start: usize,
    tokens: Vec<Token>,
    /// How many modules are open: lexing stops when the outermost one ends.
    depth: usize,
}

impl<'a> Lexer<'a> {
    fn new(source: &'a str, start: usize) -> Self {
        let line = source[..start].matches('\n').count() as u32 + 1;
        let line_start = source[..start].rfind('\n').map_or(0, |at| at + 1);
        Self {
            source,
            bytes: source.as_bytes(),
            pos: start,
            line,
            line_start,
            tokens: Vec::new(),
            depth: 0,
        }
    }

    fn run(mut self) -> Result<Vec<Token>, LexError> {
        loop {
            self.skip_trivia()?;
            if self.pos >= self.bytes.len() {
                break;
            }
            let start = self.pos;
            let tok = self.token()?;
            let ended = tok == Tok::End;
            self.push(tok, start);
            if ended {
                self.depth = self.depth.saturating_sub(1);
                if self.depth == 0 {
                    break;
                }
            }
        }
        let end = self.pos.min(self.bytes.len());
        self.push(Tok::Eof, end);
        Ok(self.tokens)
    }

    fn push(&mut self, tok: Tok, start: usize) {
        let column = self.source[self.line_start..start].chars().count() as u32;
        self.tokens.push(Token { tok, span: Span::new(start, self.pos), line: self.line, column });
    }

    fn error<T>(&self, message: impl Into<String>, start: usize) -> Result<T, LexError> {
        Err(LexError { message: message.into(), span: Span::new(start, self.pos.max(start + 1)) })
    }

    fn peek(&self, at: usize) -> u8 {
        self.bytes.get(self.pos + at).copied().unwrap_or(0)
    }

    fn rest(&self) -> &'a str {
        &self.source[self.pos..]
    }

    fn newline(&mut self) {
        self.line += 1;
        self.line_start = self.pos;
    }

    /// Skips whitespace and comments.
    fn skip_trivia(&mut self) -> Result<(), LexError> {
        loop {
            match self.peek(0) {
                b'\n' => {
                    self.pos += 1;
                    self.newline();
                }
                b' ' | b'\t' | b'\r' | 0x0c => self.pos += 1,
                b'\\' if self.peek(1) == b'*' => {
                    while self.pos < self.bytes.len() && self.bytes[self.pos] != b'\n' {
                        self.pos += 1;
                    }
                }
                b'(' if self.peek(1) == b'*' => self.block_comment()?,
                _ => return Ok(()),
            }
        }
    }

    /// Skips a `(* ... *)` comment, which may nest.
    fn block_comment(&mut self) -> Result<(), LexError> {
        let start = self.pos;
        let mut depth = 0usize;
        while self.pos < self.bytes.len() {
            match (self.peek(0), self.peek(1)) {
                (b'(', b'*') => {
                    depth += 1;
                    self.pos += 2;
                }
                (b'*', b')') => {
                    depth -= 1;
                    self.pos += 2;
                    if depth == 0 {
                        return Ok(());
                    }
                }
                (b'\n', _) => {
                    self.pos += 1;
                    self.newline();
                }
                _ => self.pos += 1,
            }
        }
        self.error("comment not closed", start)
    }

    fn token(&mut self) -> Result<Tok, LexError> {
        let start = self.pos;
        let c = self.peek(0);
        if c == b'-' && self.run_of(b'-') >= 4 {
            self.pos += self.run_of(b'-');
            if self.rest().trim_start_matches([' ', '\t']).starts_with("MODULE") {
                self.depth += 1;
            }
            return Ok(Tok::Dashes);
        }
        if c == b'=' && self.run_of(b'=') >= 4 {
            self.pos += self.run_of(b'=');
            return Ok(Tok::End);
        }
        if c.is_ascii_digit() {
            return self.number_or_word(start);
        }
        if c == b'_' && self.follows_subscripted() {
            self.pos += 1;
            return Ok(Tok::Op("_"));
        }
        if c.is_ascii_alphabetic() || c == b'_' && self.peek(1).is_ascii_alphanumeric() {
            return Ok(self.word());
        }
        if c == b'"' {
            return self.string(start);
        }
        if c == b'\\' {
            return self.backslash(start);
        }
        if c >= 0x80 {
            let ch = self.rest().chars().next().unwrap_or('\0');
            if let Some((_, op)) = UNICODE.iter().find(|(u, _)| *u == ch) {
                self.pos += ch.len_utf8();
                return Ok(Tok::Op(op));
            }
            self.pos += ch.len_utf8();
            return self.error(format!("unexpected character `{ch}`"), start);
        }
        for (spelling, op) in SYMBOLS {
            if self.rest().starts_with(spelling) {
                self.pos += spelling.len();
                return Ok(Tok::Op(op));
            }
        }
        self.pos += 1;
        self.error(format!("unexpected character `{}`", c as char), start)
    }

    /// Whether the last token is a `]` or `>>` right before the cursor: `[A]_v` and `<<A>>_v`
    /// take a subscript.
    fn follows_subscripted(&self) -> bool {
        self.tokens.last().is_some_and(|last| {
            matches!(last.tok, Tok::Op("]" | ">>")) && last.span.end as usize == self.pos
        })
    }

    fn run_of(&self, byte: u8) -> usize {
        self.bytes[self.pos..].iter().take_while(|&&b| b == byte).count()
    }

    /// A number, or a name that starts with digits: `1aMessage` and `2PCwithBTM` are names, as a
    /// name is any run of letters, digits and `_` with at least one letter.
    fn number_or_word(&mut self, start: usize) -> Result<Tok, LexError> {
        let len = self.bytes[self.pos..]
            .iter()
            .take_while(|b| b.is_ascii_alphanumeric() || **b == b'_')
            .count();
        let word = &self.source[self.pos..self.pos + len];
        if word.bytes().any(|b| b.is_ascii_alphabetic()) {
            self.pos += len;
            return Ok(Tok::Ident(word.to_string()));
        }
        while self.peek(0).is_ascii_digit() {
            self.pos += 1;
        }
        let text = &self.source[start..self.pos];
        match text.parse::<i64>() {
            Ok(n) => Ok(Tok::Number(n)),
            Err(_) => self.error(format!("number `{text}` is too large"), start),
        }
    }

    fn word(&mut self) -> Tok {
        let start = self.pos;
        while self.peek(0).is_ascii_alphanumeric() || self.peek(0) == b'_' {
            self.pos += 1;
        }
        let word = &self.source[start..self.pos];
        // `WF_vars(A)`: the subscript is lexed on its own.
        for fairness in ["WF_", "SF_"] {
            if word.starts_with(fairness) {
                self.pos = start + 3;
                return Tok::Keyword(if fairness == "WF_" { "WF_" } else { "SF_" });
            }
        }
        match KEYWORDS.iter().find(|k| **k == word) {
            Some(keyword) => Tok::Keyword(keyword),
            None => Tok::Ident(word.to_string()),
        }
    }

    fn string(&mut self, start: usize) -> Result<Tok, LexError> {
        self.pos += 1;
        let mut text = String::new();
        loop {
            let Some(ch) = self.rest().chars().next() else {
                return self.error("string not closed", start);
            };
            self.pos += ch.len_utf8();
            match ch {
                '"' => return Ok(Tok::String(text)),
                '\n' => return self.error("string not closed on its line", start),
                '\\' => {
                    let escaped = self.rest().chars().next().unwrap_or('\0');
                    self.pos += escaped.len_utf8();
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
    }

    fn backslash(&mut self, start: usize) -> Result<Tok, LexError> {
        if self.peek(1) == b'/' {
            self.pos += 2;
            return Ok(Tok::Op("\\/"));
        }
        let letters =
            self.bytes[self.pos + 1..].iter().take_while(|b| b.is_ascii_alphabetic()).count();
        if letters == 0 {
            self.pos += 1;
            return Ok(Tok::Op("\\"));
        }
        let word = &self.source[self.pos + 1..self.pos + 1 + letters];
        if let Some(radix) = number_radix(word, self.bytes.get(self.pos + 2).copied()) {
            self.pos += 2;
            let digits_start = self.pos;
            while self.peek(0).is_ascii_hexdigit() {
                self.pos += 1;
            }
            let digits = &self.source[digits_start..self.pos];
            return match i64::from_str_radix(digits, radix) {
                Ok(n) => Ok(Tok::Number(n)),
                Err(_) => self.error(format!("bad number `\\{word}{digits}`"), start),
            };
        }
        match BACKSLASH_WORDS.iter().find(|(w, _)| *w == word) {
            Some((_, op)) => {
                self.pos += 1 + letters;
                Ok(Tok::Op(op))
            }
            None => {
                self.pos += 1 + letters;
                self.error(format!("unknown operator `\\{word}`"), start)
            }
        }
    }
}

/// `\b101`, `\o17` and `\hFF` are numbers: the radix, if `word` starts one.
fn number_radix(word: &str, next: Option<u8>) -> Option<u32> {
    let next = next?;
    match word.as_bytes()[0] {
        b'b' if next == b'0' || next == b'1' => Some(2),
        b'o' if next.is_ascii_digit() => Some(8),
        b'h' if word.len() == 1 && next.is_ascii_hexdigit() => Some(16),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn toks(source: &str) -> Vec<Tok> {
        lex(source).unwrap().into_iter().map(|t| t.tok).collect()
    }

    #[test]
    fn skips_text_around_the_module() {
        let toks = toks("prose\n---- MODULE M ----\nx == 1\n====\nmore prose \"");
        assert_eq!(toks[0], Tok::Dashes);
        assert_eq!(toks[1], Tok::Keyword("MODULE"));
        assert_eq!(toks.last(), Some(&Tok::Eof));
        assert!(toks.contains(&Tok::End));
    }

    #[test]
    fn canonicalizes_operator_spellings() {
        let toks = toks("---- MODULE M ----\na \\land b \\lor c /= d =< e \\union f\n====");
        let ops: Vec<_> =
            toks.iter().filter_map(|t| if let Tok::Op(o) = t { Some(*o) } else { None }).collect();
        assert_eq!(ops, ["/\\", "\\/", "#", "<=", "\\cup"]);
    }

    #[test]
    fn keeps_columns_and_skips_comments() {
        let tokens =
            lex("---- MODULE M ----\n(* a (* nested *) comment *)\n  /\\ x \\* trailing\n====")
                .unwrap();
        let and = tokens.iter().find(|t| t.tok == Tok::Op("/\\")).unwrap();
        assert_eq!((and.line, and.column), (3, 2));
    }

    #[test]
    fn names_may_start_with_digits() {
        let toks = toks("---- MODULE 2PC ----\n1aMessage == 12\n====");
        assert_eq!(toks[2], Tok::Ident("2PC".into()));
        assert_eq!(&toks[4..7], &[Tok::Ident("1aMessage".into()), Tok::Op("=="), Tok::Number(12)]);
    }

    #[test]
    fn parenthesized_operators_are_their_backslash_names() {
        let toks = toks("---- MODULE M ----\nB1 (+) B2 == B1 (-) B2 (\\X) C\n-. a == a ^^ b\n====");
        let ops: Vec<_> =
            toks.iter().filter_map(|t| if let Tok::Op(o) = t { Some(*o) } else { None }).collect();
        assert_eq!(ops, ["\\oplus", "==", "\\ominus", "\\otimes", "-.", "==", "^^"]);
    }

    #[test]
    fn splits_fairness_subscripts_and_numbers() {
        let toks = toks("---- MODULE M ----\nWF_vars(A) \\o \\o17 1..3\n====");
        assert_eq!(&toks[4..7], &[Tok::Keyword("WF_"), Tok::Ident("vars".into()), Tok::Op("(")]);
        assert!(toks.contains(&Tok::Op("\\o")));
        assert!(toks.contains(&Tok::Number(15)));
        assert!(toks.contains(&Tok::Op("..")));
    }
}
