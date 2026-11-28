//! Tokens to a [`Module`].
//!
//! Operators are parsed by precedence (a Pratt parser) with TLA+'s precedence ranges: any
//! expression TLA+ accepts has non-overlapping ranges between neighbouring operators, so either
//! end of a range orders them the same way. Aligned `/\` and `\/` lists use the offside rule: a
//! token at or left of a bullet's column ends that bullet's item. Inside brackets the rule is
//! off, as their extent is already clear.

use crate::{
    ast::*,
    lexer::{LexError, Tok, Token, lex},
    span::Span,
};

/// Why the source isn't a module spock can read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {
    pub message: String,
    pub span: Span,
}

impl From<LexError> for ParseError {
    fn from(err: LexError) -> Self {
        Self { message: err.message, span: err.span }
    }
}

type Result<T> = std::result::Result<T, ParseError>;

/// Parses the first module in `source`.
pub fn parse_module(source: &str) -> Result<Module> {
    let tokens = lex(source)?;
    Parser { tokens: &tokens, pos: 0, floors: Vec::new() }.module()
}

/// Parses a single expression, for tests and tools.
pub fn parse_expr(source: &str) -> Result<Expr> {
    let wrapped = format!("---- MODULE Expr ----\nexpr == {source}\n====");
    let module = parse_module(&wrapped)?;
    match module.units.into_iter().next() {
        Some(Unit::Definition(Definition {
            kind: DefinitionKind::Operator { body, .. }, ..
        })) => Ok(body),
        _ => Err(ParseError { message: "not an expression".into(), span: Span::default() }),
    }
}

/// How an infix operator groups with itself.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Assoc {
    Left,
    Right,
    None,
}

/// An infix operator's precedence (the low end of its TLA+ range) and grouping.
pub(crate) fn infix(op: &str) -> Option<(u8, Assoc)> {
    use Assoc::*;
    Some(match op {
        "=>" => (1, Right),
        "<=>" | "~>" | "-+->" => (2, None),
        "/\\" | "\\/" => (3, Left),
        "=" | "#" | "<" | ">" | "<=" | ">=" | "\\in" | "\\notin" | "\\subseteq" | "\\subset"
        | "\\supseteq" | "\\supset" | "\\prec" | "\\succ" | "\\preceq" | "\\succeq"
        | "\\sqsubset" | "\\sqsubseteq" | "\\sqsupset" | "\\sqsupseteq" | "\\sim" | "\\simeq"
        | "\\approx" | "\\cong" | "\\asymp" | "\\doteq" | "\\propto" | "|-" | "-|" | "|="
        | "=|" | ":=" | "::=" | "\\ll" | "\\gg" => (5, None),
        "\\cdot" => (5, Left),
        "@@" => (6, Left),
        ":>" | "<:" => (7, None),
        "\\cup" | "\\cap" => (8, Left),
        "\\" => (8, None),
        ".." | "..." => (9, None),
        "\\sqcap" | "\\sqcup" | "\\uplus" | "$" | "$$" | "??" | "##" => (9, Left),
        "\\wr" | "!!" => (9, None),
        "+" | "++" | "%%" | "|" | "||" | "\\oplus" | "\\X" => (10, Left),
        "%" => (10, None),
        "-" | "--" | "\\ominus" => (11, Left),
        "*" | "**" | "\\o" | "&" | "&&" | "\\odot" | "\\otimes" | "\\bullet" | "\\star"
        | "\\bigcirc" => (13, Left),
        "/" | "//" | "\\div" | "\\oslash" => (13, None),
        "^" | "^^" => (14, None),
        _ => return Option::None,
    })
}

/// Every operator the TLA+ parser may put in an [`ExprKind::Op`] or use as a name, by its
/// canonical spelling: what `.spock` writes in backticks.
pub(crate) const OPERATOR_SYMBOLS: &[&str] = &[
    "=>",
    "<=>",
    "~>",
    "-+->",
    "/\\",
    "\\/",
    "=",
    "#",
    "<",
    ">",
    "<=",
    ">=",
    "\\in",
    "\\notin",
    "\\subseteq",
    "\\subset",
    "\\supseteq",
    "\\supset",
    "\\prec",
    "\\succ",
    "\\preceq",
    "\\succeq",
    "\\sqsubset",
    "\\sqsubseteq",
    "\\sqsupset",
    "\\sqsupseteq",
    "\\sim",
    "\\simeq",
    "\\approx",
    "\\cong",
    "\\asymp",
    "\\doteq",
    "\\propto",
    "|-",
    "-|",
    "|=",
    "=|",
    ":=",
    "::=",
    "\\ll",
    "\\gg",
    "\\cdot",
    "@@",
    ":>",
    "<:",
    "\\cup",
    "\\cap",
    "\\",
    "..",
    "...",
    "\\sqcap",
    "\\sqcup",
    "\\uplus",
    "$",
    "$$",
    "??",
    "##",
    "\\wr",
    "!!",
    "+",
    "++",
    "%%",
    "|",
    "||",
    "\\oplus",
    "\\X",
    "%",
    "-",
    "--",
    "\\ominus",
    "*",
    "**",
    "\\o",
    "&",
    "&&",
    "\\odot",
    "\\otimes",
    "\\bullet",
    "\\star",
    "\\bigcirc",
    "/",
    "//",
    "\\div",
    "\\oslash",
    "^",
    "^^",
    "^+",
    "^*",
    "^#",
    "-.",
    "~",
];

/// Postfix operators bind tighter than any infix one.
const POSTFIX: u8 = 15;

/// The postfix operators a module may define.
pub(crate) fn is_postfix(op: &str) -> bool {
    matches!(op, "^+" | "^*" | "^#")
}

/// Whether `op` is the symbol of an operator a module may define or pass as an argument.
fn is_operator_symbol(op: &str) -> bool {
    infix(op).is_some() || is_postfix(op) || op == "-."
}

/// Keywords that start a unit when they appear at column 0, used to skip proofs.
const UNIT_KEYWORDS: &[&str] = &[
    "CONSTANT",
    "CONSTANTS",
    "VARIABLE",
    "VARIABLES",
    "ASSUME",
    "ASSUMPTION",
    "AXIOM",
    "THEOREM",
    "LEMMA",
    "PROPOSITION",
    "COROLLARY",
    "LOCAL",
    "INSTANCE",
    "RECURSIVE",
    "USE",
    "HIDE",
];

static EOF: Tok = Tok::Eof;

struct Parser<'t> {
    tokens: &'t [Token],
    pos: usize,
    /// The columns of the open bullets, innermost last; `-1` inside brackets.
    floors: Vec<i64>,
}

impl<'t> Parser<'t> {
    // ---- tokens ----

    /// The next token, ignoring the offside rule.
    fn raw(&self) -> &'t Token {
        &self.tokens[self.pos.min(self.tokens.len() - 1)]
    }

    fn raw_at(&self, ahead: usize) -> &'t Tok {
        &self.tokens[(self.pos + ahead).min(self.tokens.len() - 1)].tok
    }

    fn offside(&self, token: &Token) -> bool {
        self.floors.last().is_some_and(|&floor| i64::from(token.column) <= floor)
    }

    /// The next token, or [`Tok::Eof`] if the offside rule ends the expression here.
    fn peek(&self) -> &'t Tok {
        let token = self.raw();
        if self.offside(token) { &EOF } else { &token.tok }
    }

    fn bump(&mut self) -> &'t Token {
        let token = self.raw();
        if self.pos < self.tokens.len() - 1 {
            self.pos += 1;
        }
        token
    }

    /// The end of the last token consumed.
    fn last_end(&self) -> u32 {
        self.tokens[self.pos.saturating_sub(1)].span.end
    }

    fn span_from(&self, start: Span) -> Span {
        Span { start: start.start, end: self.last_end().max(start.end) }
    }

    fn at_op(&self, op: &str) -> bool {
        matches!(self.peek(), Tok::Op(o) if *o == op)
    }

    fn at_keyword(&self, keyword: &str) -> bool {
        matches!(self.peek(), Tok::Keyword(k) if *k == keyword)
    }

    fn eat_op(&mut self, op: &str) -> bool {
        let at = self.at_op(op);
        if at {
            self.bump();
        }
        at
    }

    fn eat_keyword(&mut self, keyword: &str) -> bool {
        let at = self.at_keyword(keyword);
        if at {
            self.bump();
        }
        at
    }

    fn error<T>(&self, message: impl Into<String>) -> Result<T> {
        let token = self.raw();
        let found = match &token.tok {
            Tok::Ident(name) => format!("`{name}`"),
            Tok::Number(n) => format!("`{n}`"),
            Tok::String(s) => format!("\"{s}\""),
            Tok::Keyword(k) => format!("`{k}`"),
            Tok::Op(o) => format!("`{o}`"),
            Tok::Dashes => "`----`".into(),
            Tok::End => "`====`".into(),
            Tok::Eof => "the end of the module".into(),
        };
        Err(ParseError { message: format!("{}, found {found}", message.into()), span: token.span })
    }

    fn expect_op(&mut self, op: &str) -> Result<Span> {
        if self.at_op(op) { Ok(self.bump().span) } else { self.error(format!("expected `{op}`")) }
    }

    fn expect_keyword(&mut self, keyword: &str) -> Result<Span> {
        if self.at_keyword(keyword) {
            Ok(self.bump().span)
        } else {
            self.error(format!("expected `{keyword}`"))
        }
    }

    fn ident(&mut self) -> Result<Name> {
        match self.peek() {
            Tok::Ident(text) => {
                let span = self.bump().span;
                Ok(Name { text: text.clone(), span })
            }
            _ => self.error("expected a name"),
        }
    }

    /// A record field's name: any name, keywords included.
    fn field_name(&mut self) -> Result<Name> {
        match self.peek() {
            Tok::Ident(text) => {
                let span = self.bump().span;
                Ok(Name { text: text.clone(), span })
            }
            Tok::Keyword(keyword) => {
                let span = self.bump().span;
                Ok(Name { text: (*keyword).to_string(), span })
            }
            _ => self.error("expected a field name"),
        }
    }

    /// Runs `f` with the offside rule off, as inside brackets.
    fn bracketed<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        self.floors.push(-1);
        let result = f(self);
        self.floors.pop();
        result
    }

    fn comma_list<T>(&mut self, mut item: impl FnMut(&mut Self) -> Result<T>) -> Result<Vec<T>> {
        let mut items = vec![item(self)?];
        while self.eat_op(",") {
            items.push(item(self)?);
        }
        Ok(items)
    }

    // ---- modules ----

    fn module(&mut self) -> Result<Module> {
        let start = self.raw().span;
        if *self.peek() != Tok::Dashes {
            return self.error("expected `---- MODULE`");
        }
        self.bump();
        self.expect_keyword("MODULE")?;
        let name = self.ident()?;
        if *self.peek() == Tok::Dashes {
            self.bump();
        }
        let extends =
            if self.eat_keyword("EXTENDS") { self.comma_list(Self::ident)? } else { Vec::new() };
        let mut units = Vec::new();
        loop {
            match self.peek() {
                Tok::End => {
                    self.bump();
                    break;
                }
                Tok::Eof => return self.error("expected `====` to end the module"),
                _ => self.unit(&mut units)?,
            }
        }
        Ok(Module { name, extends, units, span: self.span_from(start) })
    }

    fn unit(&mut self, units: &mut Vec<Unit>) -> Result<()> {
        match self.peek() {
            Tok::Dashes => {
                if matches!(self.raw_at(1), Tok::Keyword("MODULE")) {
                    units.push(Unit::Module(self.module()?));
                } else {
                    self.bump();
                }
            }
            Tok::Keyword("CONSTANT" | "CONSTANTS") => {
                self.bump();
                units.push(Unit::Constants(self.comma_list(Self::op_decl)?));
            }
            Tok::Keyword("VARIABLE" | "VARIABLES") => {
                self.bump();
                let names = self.comma_list(Self::ident)?;
                units.push(Unit::Variables(
                    names.into_iter().map(|name| VarDecl { name, ty: None }).collect(),
                ));
            }
            Tok::Keyword("RECURSIVE") => {
                self.bump();
                units.push(Unit::Recursive(self.comma_list(Self::op_decl)?));
            }
            Tok::Keyword("ASSUME" | "ASSUMPTION" | "AXIOM") => {
                self.bump();
                let name = self.optional_unit_name();
                let body = self.expr()?;
                units.push(Unit::Assume { name, body });
            }
            Tok::Keyword("THEOREM" | "LEMMA" | "PROPOSITION" | "COROLLARY") => {
                let start = self.bump().span;
                let name = self.optional_unit_name();
                let body = if name.is_some() { self.theorem_statement() } else { None };
                // `THEOREM T == ASSUME ... PROVE ...` often starts `ASSUME` on a line of its own.
                self.eat_keyword("ASSUME");
                self.skip_to_next_unit();
                units.push(Unit::Theorem { name, body, span: self.span_from(start) });
            }
            Tok::Keyword("USE" | "HIDE") => {
                self.bump();
                self.skip_to_next_unit();
            }
            Tok::Keyword("LOCAL") => {
                self.bump();
                if self.at_keyword("INSTANCE") {
                    units.push(Unit::Instance(self.instance(true)?));
                } else {
                    units.push(Unit::Definition(self.definition(true)?));
                }
            }
            Tok::Keyword("INSTANCE") => units.push(Unit::Instance(self.instance(false)?)),
            _ => units.push(Unit::Definition(self.definition(false)?)),
        }
        Ok(())
    }

    /// `Name ==` before an assumption or theorem.
    fn optional_unit_name(&mut self) -> Option<Name> {
        if matches!(self.peek(), Tok::Ident(_)) && matches!(self.raw_at(1), Tok::Op("==")) {
            let name = self.ident().ok();
            self.bump();
            name
        } else {
            None
        }
    }

    /// Skips a proof or directive: up to the next token at column 0 that starts a unit.
    /// A theorem's statement, if it is an expression this parser can tell from the proof
    /// after it. The statement ends where the proof starts (`BY`, `OBVIOUS`, `OMITTED`,
    /// `PROOF`, or a step such as `<1>1` that starts a line), or where the next unit does. A
    /// sequent (`ASSUME ... PROVE ...`) isn't an expression.
    fn theorem_statement(&mut self) -> Option<Expr> {
        if self.at_keyword("ASSUME") {
            return None;
        }
        let start = self.pos;
        let mut depth = 0i32;
        while self.pos < self.tokens.len() - 1 {
            let token = self.raw();
            let starts_line = self.pos > start && self.tokens[self.pos - 1].line != token.line;
            let ends = match &token.tok {
                Tok::Eof | Tok::End => true,
                Tok::Dashes => token.column == 0,
                Tok::Keyword(k) if token.column == 0 && UNIT_KEYWORDS.contains(k) => true,
                Tok::Keyword("BY" | "OBVIOUS" | "OMITTED" | "PROOF") => depth == 0,
                Tok::Op("<") => depth == 0 && starts_line,
                Tok::Op("(" | "[" | "{" | "<<") => {
                    depth += 1;
                    false
                }
                Tok::Op(")" | "]" | "}" | ">>") => {
                    depth -= 1;
                    false
                }
                _ => token.column == 0 && self.pos > start && self.at_definition_header(),
            };
            if ends {
                break;
            }
            self.bump();
        }
        let end = self.pos;
        let mut statement = self.tokens[start..end].to_vec();
        statement.push(self.tokens[self.tokens.len() - 1].clone());
        let mut parser = Parser { tokens: &statement, pos: 0, floors: Vec::new() };
        let body = parser.expr().ok()?;
        matches!(parser.peek(), Tok::Eof).then_some(body)
    }

    fn skip_to_next_unit(&mut self) {
        loop {
            let token = self.raw();
            match &token.tok {
                Tok::Eof | Tok::End => return,
                Tok::Dashes if token.column == 0 => return,
                Tok::Keyword(k) if token.column == 0 && UNIT_KEYWORDS.contains(k) => return,
                _ if token.column == 0 && self.at_definition_header() => return,
                _ => {
                    self.bump();
                }
            }
        }
    }

    /// Whether the next tokens start a definition: `Op ==`, `Op(`, `f[`, `a + b ==`, `-. a ==`
    /// or `L^+ ==`.
    fn at_definition_header(&self) -> bool {
        match (self.raw_at(0), self.raw_at(1), self.raw_at(2), self.raw_at(3)) {
            (Tok::Ident(_), Tok::Op("==" | "(" | "["), _, _) => true,
            (Tok::Ident(_), Tok::Op(op), Tok::Ident(_), Tok::Op("==")) => is_operator_symbol(op),
            (Tok::Op(op), Tok::Ident(_), Tok::Op("=="), _) => is_operator_symbol(op),
            (Tok::Ident(_), Tok::Op(op), Tok::Op("=="), _) => is_postfix(op),
            _ => false,
        }
    }

    /// An operator symbol where a name is expected, as in `M!+` or `_ + _`.
    fn op_symbol(&mut self) -> Result<Name> {
        match self.peek() {
            Tok::Op(op) if is_operator_symbol(op) => {
                let span = self.bump().span;
                Ok(Name { text: (*op).to_string(), span })
            }
            _ => self.error("expected an operator symbol"),
        }
    }

    /// A declared operator: `c`, `F(_, _)`, or an operator by its symbol: `_ + _`, `-. _` or
    /// `_ ^+`.
    fn op_decl(&mut self) -> Result<OpDecl> {
        if self.eat_op("_") {
            let name = self.op_symbol()?;
            let arity = if is_postfix(&name.text) { 1 } else { 2 };
            if arity == 2 {
                self.expect_op("_")?;
            }
            return Ok(OpDecl::new(name, arity));
        }
        if matches!(self.peek(), Tok::Op("-." | "-")) && matches!(self.raw_at(1), Tok::Op("_")) {
            let span = self.bump().span;
            self.bump();
            return Ok(OpDecl::new(Name { text: "-.".into(), span }, 1));
        }
        let name = self.ident()?;
        let mut arity = 0;
        if self.eat_op("(") {
            arity = self.comma_list(|p| p.expect_op("_"))?.len();
            self.expect_op(")")?;
        }
        Ok(OpDecl::new(name, arity))
    }

    fn instance(&mut self, local: bool) -> Result<Instance> {
        let start = self.expect_keyword("INSTANCE")?;
        let module = self.ident()?;
        let mut substitutions = Vec::new();
        if self.eat_keyword("WITH") {
            substitutions = self.comma_list(|p| {
                let name = match p.peek() {
                    Tok::Op(op) => {
                        let span = p.bump().span;
                        Name { text: (*op).to_string(), span }
                    }
                    _ => p.ident()?,
                };
                p.expect_op("<-")?;
                Ok((name, p.expr()?))
            })?;
        }
        Ok(Instance { local, module, substitutions, span: self.span_from(start) })
    }

    fn definition(&mut self, local: bool) -> Result<Definition> {
        let start = self.raw().span;
        // A prefix operator definition: `-. a == e` or `~ a == e`.
        if matches!(self.peek(), Tok::Op("-." | "-"))
            && matches!(self.raw_at(1), Tok::Ident(_))
            && matches!(self.raw_at(2), Tok::Op("=="))
        {
            let name_span = self.bump().span;
            let param = self.ident()?;
            self.expect_op("==")?;
            let body = self.expr()?;
            let name = Name { text: "-.".into(), span: name_span };
            let params = vec![OpDecl::new(param, 0)];
            let kind = DefinitionKind::Operator { params, body };
            return Ok(Definition { local, name, kind, span: self.span_from(start) });
        }
        let first = self.ident()?;
        // An infix operator definition: `a \prec b == e`.
        if let Tok::Op(op) = self.peek()
            && is_operator_symbol(op)
            && matches!(self.raw_at(1), Tok::Ident(_))
            && matches!(self.raw_at(2), Tok::Op("=="))
        {
            let name_span = self.bump().span;
            let rhs = self.ident()?;
            self.expect_op("==")?;
            let body = self.expr()?;
            let name = Name { text: (*op).to_string(), span: name_span };
            let params = vec![OpDecl::new(first, 0), OpDecl::new(rhs, 0)];
            let kind = DefinitionKind::Operator { params, body };
            return Ok(Definition { local, name, kind, span: self.span_from(start) });
        }
        // A postfix operator definition: `L^+ == e`.
        if let Tok::Op(op) = self.peek()
            && is_postfix(op)
            && matches!(self.raw_at(1), Tok::Op("=="))
        {
            let name_span = self.bump().span;
            self.expect_op("==")?;
            let body = self.expr()?;
            let name = Name { text: (*op).to_string(), span: name_span };
            let kind = DefinitionKind::Operator { params: vec![OpDecl::new(first, 0)], body };
            return Ok(Definition { local, name, kind, span: self.span_from(start) });
        }
        let kind = if self.eat_op("[") {
            let bounds = self.bracketed(|p| p.bounds(false))?;
            self.expect_op("]")?;
            self.expect_op("==")?;
            DefinitionKind::Function { bounds, body: self.expr()? }
        } else {
            let mut params = Vec::new();
            if self.eat_op("(") {
                params = self.bracketed(|p| p.comma_list(Self::op_decl))?;
                self.expect_op(")")?;
            }
            self.expect_op("==")?;
            if self.at_keyword("INSTANCE") {
                DefinitionKind::Instance { params, instance: self.instance(local)? }
            } else {
                DefinitionKind::Operator { params, body: self.expr()? }
            }
        };
        Ok(Definition { local, name: first, kind, span: self.span_from(start) })
    }

    // ---- expressions ----

    fn expr(&mut self) -> Result<Expr> {
        self.expr_bp(0)
    }

    fn expr_bp(&mut self, min: u8) -> Result<Expr> {
        let mut lhs = self.prefix()?;
        loop {
            let start = lhs.span;
            match self.peek() {
                Tok::Op("'") if POSTFIX >= min => {
                    self.bump();
                    lhs = Expr::new(ExprKind::Prime(Box::new(lhs)), self.span_from(start));
                }
                Tok::Op(op @ ("^+" | "^*" | "^#")) if POSTFIX >= min => {
                    self.bump();
                    lhs = Expr::new(ExprKind::Op(op, vec![lhs]), self.span_from(start));
                }
                Tok::Op("[") => {
                    self.bump();
                    let args = self.bracketed(|p| p.comma_list(Self::expr))?;
                    self.expect_op("]")?;
                    lhs = Expr::new(ExprKind::FnApply(Box::new(lhs), args), self.span_from(start));
                }
                Tok::Op(".") => {
                    self.bump();
                    let field = self.field_name()?;
                    lhs = Expr::new(ExprKind::Field(Box::new(lhs), field), self.span_from(start));
                }
                &Tok::Op(op) => {
                    let Some((prec, assoc)) = infix(op) else {
                        break;
                    };
                    if prec < min {
                        break;
                    }
                    self.bump();
                    let next = if assoc == Assoc::Right { prec } else { prec + 1 };
                    let rhs = self.expr_bp(next)?;
                    lhs = match op {
                        // A chain is one node, so `(A \X B) \X C`, a set of pairs, stays apart
                        // from `A \X B \X C`, a set of triples.
                        "/\\" | "\\/" | "\\X" => {
                            let mut items = vec![lhs, rhs];
                            while self.eat_op(op) {
                                items.push(self.expr_bp(next)?);
                            }
                            let kind = match op {
                                "/\\" => ExprKind::And(items),
                                "\\/" => ExprKind::Or(items),
                                _ => ExprKind::Times(items),
                            };
                            Expr::new(kind, self.span_from(start))
                        }
                        _ => Expr::new(ExprKind::Op(op, vec![lhs, rhs]), self.span_from(start)),
                    };
                }
                _ => break,
            }
        }
        Ok(lhs)
    }

    fn prefix(&mut self) -> Result<Expr> {
        let start = self.raw().span;
        let kind = match self.peek().clone() {
            Tok::Number(n) => {
                self.bump();
                ExprKind::Number(n)
            }
            Tok::String(s) => {
                self.bump();
                ExprKind::String(s)
            }
            Tok::Keyword("TRUE") => {
                self.bump();
                ExprKind::Bool(true)
            }
            Tok::Keyword("FALSE") => {
                self.bump();
                ExprKind::Bool(false)
            }
            Tok::Keyword(set @ ("BOOLEAN" | "STRING")) => {
                let span = self.bump().span;
                ExprKind::Name(Name { text: set.to_string(), span }, Vec::new())
            }
            Tok::Ident(_) => {
                if let Some(labeled) = self.labeled()? {
                    return Ok(labeled);
                }
                return self.name_expr();
            }
            Tok::Op("(") => {
                self.bump();
                let inner = self.bracketed(Self::expr)?;
                self.expect_op(")")?;
                return Ok(Expr::new(inner.kind, self.span_from(start)));
            }
            Tok::Op("{") => return self.set_expr(),
            Tok::Op("[") => return self.bracket_expr(),
            Tok::Op("<<") => return self.tuple_expr(),
            Tok::Op("/\\" | "\\/") => return self.junction(),
            Tok::Op("~") => {
                self.bump();
                ExprKind::Op("~", vec![self.expr_bp(5)?])
            }
            Tok::Op("-" | "-.") => {
                self.bump();
                ExprKind::Op("-.", vec![self.expr_bp(13)?])
            }
            Tok::Op("[]") => {
                self.bump();
                ExprKind::Always(Box::new(self.expr_bp(5)?))
            }
            Tok::Op("<>") => {
                self.bump();
                ExprKind::Eventually(Box::new(self.expr_bp(5)?))
            }
            Tok::Op(q @ ("\\A" | "\\E")) => {
                self.bump();
                let bounds = self.bounds(true)?;
                self.expect_op(":")?;
                let body = Box::new(self.expr()?);
                if q == "\\A" {
                    ExprKind::Forall(bounds, body)
                } else {
                    ExprKind::Exists(bounds, body)
                }
            }
            Tok::Op(q @ ("\\AA" | "\\EE")) => {
                self.bump();
                let names = self.comma_list(Self::ident)?;
                self.expect_op(":")?;
                let body = Box::new(self.expr()?);
                ExprKind::TemporalQuantifier { forall: q == "\\AA", names, body }
            }
            Tok::Op("@") => {
                self.bump();
                ExprKind::At
            }
            Tok::Keyword("IF") => {
                self.bump();
                let cond = self.expr()?;
                self.expect_keyword("THEN")?;
                let then = self.expr()?;
                self.expect_keyword("ELSE")?;
                let otherwise = self.expr()?;
                ExprKind::If(Box::new(cond), Box::new(then), Box::new(otherwise))
            }
            Tok::Keyword("CASE") => {
                self.bump();
                self.case_arms()?
            }
            Tok::Keyword("LET") => {
                self.bump();
                let mut items = Vec::new();
                while !self.at_keyword("IN") {
                    if self.eat_keyword("RECURSIVE") {
                        items.push(LetItem::Recursive(self.comma_list(Self::op_decl)?));
                    } else if *self.peek() == Tok::Eof {
                        return self.error("expected `IN`");
                    } else {
                        items.push(LetItem::Definition(self.definition(false)?));
                    }
                }
                self.expect_keyword("IN")?;
                ExprKind::Let(items, Box::new(self.expr()?))
            }
            Tok::Keyword("CHOOSE") => {
                self.bump();
                let mut bounds = self.bounds(true)?;
                if bounds.len() != 1 {
                    return self.error("`CHOOSE` binds one variable");
                }
                self.expect_op(":")?;
                ExprKind::Choose(Box::new(bounds.remove(0)), Box::new(self.expr()?))
            }
            Tok::Keyword("LAMBDA") => {
                self.bump();
                let names = self.comma_list(Self::ident)?;
                self.expect_op(":")?;
                ExprKind::Lambda(names, Box::new(self.expr()?))
            }
            Tok::Keyword("UNCHANGED") => {
                self.bump();
                ExprKind::Unchanged(Box::new(self.expr_bp(5)?))
            }
            Tok::Keyword("ENABLED") => {
                self.bump();
                ExprKind::Enabled(Box::new(self.expr_bp(5)?))
            }
            Tok::Keyword("SUBSET") => {
                self.bump();
                ExprKind::Op("SUBSET", vec![self.expr_bp(9)?])
            }
            Tok::Keyword("UNION") => {
                self.bump();
                ExprKind::Op("UNION", vec![self.expr_bp(9)?])
            }
            Tok::Keyword("DOMAIN") => {
                self.bump();
                ExprKind::Op("DOMAIN", vec![self.expr_bp(10)?])
            }
            Tok::Keyword(fairness @ ("WF_" | "SF_")) => {
                self.bump();
                let vars = Box::new(self.subscript()?);
                self.expect_op("(")?;
                let action = Box::new(self.bracketed(Self::expr)?);
                self.expect_op(")")?;
                ExprKind::Fairness { strong: fairness == "SF_", vars, action }
            }
            _ => return self.error("expected an expression"),
        };
        Ok(Expr::new(kind, self.span_from(start)))
    }

    /// A name, possibly applied to arguments, then any `!` steps: `M!Op(a)`, `Init!1`, `A!:`.
    fn name_expr(&mut self) -> Result<Expr> {
        let start = self.raw().span;
        let (name, args) = self.name_step()?;
        if !self.at_op("!") {
            return Ok(Expr::new(ExprKind::Name(name, args), self.span_from(start)));
        }
        let mut path = vec![Step::Name(name, args)];
        while self.eat_op("!") {
            path.push(self.selector()?);
        }
        Ok(Expr::new(ExprKind::Qualified(path), self.span_from(start)))
    }

    /// What follows a `!`.
    fn selector(&mut self) -> Result<Step> {
        let step = match self.peek() {
            Tok::Number(n) => Step::Nth(*n),
            Tok::Op("<") => Step::Left,
            Tok::Op(">") => Step::Right,
            Tok::Op(":") => Step::Colon,
            Tok::Op("@") => Step::At,
            Tok::Op("(") => {
                self.bump();
                let args = self.bracketed(|p| p.comma_list(Self::arg))?;
                self.expect_op(")")?;
                return Ok(Step::Args(args));
            }
            _ => {
                let (name, args) = self.name_step()?;
                return Ok(Step::Name(name, args));
            }
        };
        self.bump();
        Ok(step)
    }

    fn name_step(&mut self) -> Result<(Name, Vec<Expr>)> {
        let name = match self.peek() {
            Tok::Op(op) if is_operator_symbol(op) => self.op_symbol()?,
            _ => self.ident()?,
        };
        let mut args = Vec::new();
        if self.at_op("(") {
            self.bump();
            args = self.bracketed(|p| p.comma_list(Self::arg))?;
            self.expect_op(")")?;
        }
        Ok((name, args))
    }

    /// An argument of an operator: an expression, or an operator's symbol, as in `F(+, 0)`.
    fn arg(&mut self) -> Result<Expr> {
        if let Tok::Op(op) = self.peek()
            && is_operator_symbol(op)
            && matches!(self.raw_at(1), Tok::Op("," | ")"))
        {
            let name = self.op_symbol()?;
            let span = name.span;
            return Ok(Expr::new(ExprKind::Name(name, Vec::new()), span));
        }
        self.expr()
    }

    /// `lab :: e` or `lab(x, y) :: e`, if the next tokens are a label.
    fn labeled(&mut self) -> Result<Option<Expr>> {
        let is_label = match self.raw_at(1) {
            Tok::Op("::") => true,
            Tok::Op("(") => {
                let mut ahead = 2;
                loop {
                    if !matches!(self.raw_at(ahead), Tok::Ident(_)) {
                        break false;
                    }
                    match self.raw_at(ahead + 1) {
                        Tok::Op(",") => ahead += 2,
                        Tok::Op(")") => break matches!(self.raw_at(ahead + 2), Tok::Op("::")),
                        _ => break false,
                    }
                }
            }
            _ => false,
        };
        if !is_label {
            return Ok(None);
        }
        let start = self.raw().span;
        let name = self.ident()?;
        let mut params = Vec::new();
        if self.eat_op("(") {
            params = self.comma_list(Self::ident)?;
            self.expect_op(")")?;
        }
        self.expect_op("::")?;
        let body = self.expr()?;
        let kind = ExprKind::Label(name, params, Box::new(body));
        Ok(Some(Expr::new(kind, self.span_from(start))))
    }

    /// The subscript of `[A]_v`, `<<A>>_v`, `WF_v(A)` and `SF_v(A)`: a name, possibly
    /// qualified, a tuple, or an expression in parentheses. A subscript name takes no
    /// arguments: in `WF_vars(A)`, `(A)` is the action.
    fn subscript(&mut self) -> Result<Expr> {
        let start = self.raw().span;
        match self.peek() {
            Tok::Op("<<") => self.tuple_expr(),
            Tok::Op("(") => self.prefix(),
            Tok::Ident(_) => {
                let name = self.ident()?;
                if !self.at_op("!") {
                    return Ok(Expr::new(ExprKind::Name(name, Vec::new()), self.span_from(start)));
                }
                let mut path = vec![Step::Name(name, Vec::new())];
                while self.eat_op("!") {
                    path.push(Step::Name(self.ident()?, Vec::new()));
                }
                Ok(Expr::new(ExprKind::Qualified(path), self.span_from(start)))
            }
            _ => {
                self.error("expected a subscript: a name, a tuple, or an expression in parentheses")
            }
        }
    }

    fn case_arms(&mut self) -> Result<ExprKind> {
        let mut arms = Vec::new();
        let mut other = None;
        loop {
            if self.eat_keyword("OTHER") {
                self.expect_op("->")?;
                other = Some(Box::new(self.expr()?));
                break;
            }
            let guard = self.expr()?;
            self.expect_op("->")?;
            let body = self.expr()?;
            arms.push((guard, body));
            if !self.eat_op("[]") {
                break;
            }
        }
        Ok(ExprKind::Case(arms, other))
    }

    /// An aligned list of `/\` or `\/` items, starting at the bullet under the cursor.
    fn junction(&mut self) -> Result<Expr> {
        let first = self.raw();
        let start = first.span;
        let column = i64::from(first.column);
        let Tok::Op(bullet) = first.tok else { unreachable!("called at a bullet") };
        let mut items = Vec::new();
        loop {
            self.bump();
            self.floors.push(column);
            let item = self.expr();
            self.floors.pop();
            items.push(item?);
            let next = self.raw();
            if !(self.at_op(bullet) && i64::from(next.column) == column) {
                break;
            }
        }
        let span = self.span_from(start);
        let kind = if bullet == "/\\" { ExprKind::And(items) } else { ExprKind::Or(items) };
        Ok(Expr::new(kind, span))
    }

    /// Bound variables: `x \in S, <<y, z>> \in T, u, v \in U`, or names with no set when
    /// `unbounded` allows it (`\E x : P`).
    fn bounds(&mut self, unbounded: bool) -> Result<Vec<Bound>> {
        let mut bounds = Vec::new();
        let mut pending: Vec<Name> = Vec::new();
        loop {
            if self.eat_op("<<") {
                let names = self.comma_list(Self::ident)?;
                self.expect_op(">>")?;
                self.expect_op("\\in")?;
                let set = self.expr()?;
                bounds.push(Bound { pattern: Pattern::Tuple(names), set: Some(set) });
            } else {
                pending.push(self.ident()?);
                if self.eat_op("\\in") {
                    let set = self.expr()?;
                    for name in pending.drain(..) {
                        bounds.push(Bound { pattern: Pattern::Name(name), set: Some(set.clone()) });
                    }
                }
            }
            if !self.eat_op(",") {
                break;
            }
        }
        if !pending.is_empty() {
            if !unbounded {
                return self.error("expected `\\in` and a set");
            }
            bounds.extend(
                pending.into_iter().map(|name| Bound { pattern: Pattern::Name(name), set: None }),
            );
        }
        Ok(bounds)
    }

    fn set_expr(&mut self) -> Result<Expr> {
        let start = self.expect_op("{")?;
        let kind = self.bracketed(|p| {
            if p.at_op("}") {
                return Ok(ExprKind::SetEnum(Vec::new()));
            }
            let first = p.expr()?;
            if p.eat_op(":") {
                if let Some(bound) = as_bound(&first) {
                    return Ok(ExprKind::SetFilter(Box::new(bound), Box::new(p.expr()?)));
                }
                return Ok(ExprKind::SetMap(Box::new(first), p.bounds(false)?));
            }
            let mut items = vec![first];
            while p.eat_op(",") {
                items.push(p.expr()?);
            }
            Ok(ExprKind::SetEnum(items))
        })?;
        self.expect_op("}")?;
        Ok(Expr::new(kind, self.span_from(start)))
    }

    fn bracket_expr(&mut self) -> Result<Expr> {
        let start = self.expect_op("[")?;
        // `[A]_v` closes its bracket before the subscript.
        let mut action = None;
        let kind = self.bracketed(|p| {
            let is_field = matches!(p.peek(), Tok::Ident(_) | Tok::Keyword(_));
            if is_field && matches!(p.raw_at(1), Tok::Op("|->")) {
                return Ok(Some(ExprKind::Record(p.fields("|->")?)));
            }
            if is_field && matches!(p.raw_at(1), Tok::Op(":")) {
                return Ok(Some(ExprKind::RecordSet(p.fields(":")?)));
            }
            let first = p.expr()?;
            match p.peek() {
                Tok::Keyword("EXCEPT") => {
                    p.bump();
                    let updates = p.comma_list(Self::except_update)?;
                    Ok(Some(ExprKind::Except(Box::new(first), updates)))
                }
                Tok::Op("->") => {
                    p.bump();
                    Ok(Some(ExprKind::FnSet(Box::new(first), Box::new(p.expr()?))))
                }
                Tok::Op("|->" | ",") => {
                    let bounds = p.fn_bounds(first)?;
                    p.expect_op("|->")?;
                    Ok(Some(ExprKind::FnCons(bounds, Box::new(p.expr()?))))
                }
                _ => {
                    action = Some(first);
                    Ok(None)
                }
            }
        })?;
        self.expect_op("]")?;
        let kind = match (kind, action) {
            (Some(kind), _) => kind,
            (None, Some(action)) => {
                self.expect_op("_")?;
                let vars = self.subscript()?;
                ExprKind::BoxAction(Box::new(action), Box::new(vars))
            }
            (None, None) => unreachable!("a bracket is either an expression or an action"),
        };
        Ok(Expr::new(kind, self.span_from(start)))
    }

    /// `a |-> e, b |-> f` or `a : S, b : T`.
    fn fields(&mut self, separator: &str) -> Result<Vec<(Name, Expr)>> {
        self.comma_list(|p| {
            let name = p.field_name()?;
            p.expect_op(separator)?;
            Ok((name, p.expr()?))
        })
    }

    /// The bounds of `[x \in S, y, z \in T |-> e]`, given the first item already parsed.
    fn fn_bounds(&mut self, first: Expr) -> Result<Vec<Bound>> {
        let mut items = vec![first];
        while self.eat_op(",") {
            items.push(self.expr()?);
        }
        let mut bounds = Vec::new();
        let mut pending = Vec::new();
        for item in items {
            match item.kind {
                ExprKind::Name(name, args) if args.is_empty() => pending.push(name),
                _ => {
                    let span = item.span;
                    let Some(bound) = as_bound(&item) else {
                        return Err(ParseError { message: "expected `x \\in S`".into(), span });
                    };
                    for name in pending.drain(..) {
                        bounds.push(Bound { pattern: Pattern::Name(name), set: bound.set.clone() });
                    }
                    bounds.push(bound);
                }
            }
        }
        if !pending.is_empty() {
            return self.error("expected `\\in` and a set");
        }
        Ok(bounds)
    }

    fn except_update(&mut self) -> Result<ExceptUpdate> {
        self.expect_op("!")?;
        let mut path = Vec::new();
        loop {
            if self.eat_op("[") {
                let args = self.bracketed(|p| p.comma_list(Self::expr))?;
                self.expect_op("]")?;
                path.push(ExceptKey::Index(args));
            } else if self.eat_op(".") {
                path.push(ExceptKey::Field(self.field_name()?));
            } else {
                break;
            }
        }
        if path.is_empty() {
            return self.error("expected `[` or `.` after `!`");
        }
        self.expect_op("=")?;
        Ok(ExceptUpdate { path, value: self.expr()? })
    }

    fn tuple_expr(&mut self) -> Result<Expr> {
        let start = self.expect_op("<<")?;
        let items = self
            .bracketed(|p| if p.at_op(">>") { Ok(Vec::new()) } else { p.comma_list(Self::expr) })?;
        self.expect_op(">>")?;
        if self.at_op("_") {
            self.bump();
            let vars = self.subscript()?;
            let [action] = <[Expr; 1]>::try_from(items).map_err(|_| ParseError {
                message: "`<<A>>_v` takes one action".into(),
                span: start,
            })?;
            let kind = ExprKind::AngleAction(Box::new(action), Box::new(vars));
            return Ok(Expr::new(kind, self.span_from(start)));
        }
        Ok(Expr::new(ExprKind::Tuple(items), self.span_from(start)))
    }
}

/// `x \in S` or `<<x, y>> \in S` as a bound, if `expr` has that shape.
pub(crate) fn as_bound(expr: &Expr) -> Option<Bound> {
    let ExprKind::Op("\\in", args) = &expr.kind else {
        return None;
    };
    let pattern = match &args[0].kind {
        ExprKind::Name(name, a) if a.is_empty() => Pattern::Name(name.clone()),
        ExprKind::Tuple(items) => Pattern::Tuple(
            items
                .iter()
                .map(|item| match &item.kind {
                    ExprKind::Name(name, a) if a.is_empty() => Some(name.clone()),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?,
        ),
        _ => return None,
    };
    Some(Bound { pattern, set: Some(args[1].clone()) })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A compact rendering of an expression's structure.
    fn show(expr: &Expr) -> String {
        match &expr.kind {
            ExprKind::Bool(b) => b.to_string(),
            ExprKind::Number(n) => n.to_string(),
            ExprKind::String(s) => format!("{s:?}"),
            ExprKind::Name(n, args) if args.is_empty() => n.text.clone(),
            ExprKind::Name(n, args) => format!("{}({})", n.text, list(args)),
            ExprKind::Qualified(steps) => steps
                .iter()
                .map(|step| match step {
                    Step::Name(n, args) if args.is_empty() => n.text.clone(),
                    Step::Name(n, args) => format!("{}({})", n.text, list(args)),
                    Step::Nth(n) => n.to_string(),
                    Step::Left => "<".into(),
                    Step::Right => ">".into(),
                    Step::Colon => ":".into(),
                    Step::At => "@".into(),
                    Step::Args(args) => format!("({})", list(args)),
                })
                .collect::<Vec<_>>()
                .join("!"),
            ExprKind::Label(name, _, body) => format!("({}:: {})", name.text, show(body)),
            ExprKind::Op(op, args) => format!("({op} {})", list(args)),
            ExprKind::And(items) => format!("(and {})", list(items)),
            ExprKind::Or(items) => format!("(or {})", list(items)),
            ExprKind::Times(items) => format!("(X {})", list(items)),
            ExprKind::Prime(e) => format!("{}'", show(e)),
            ExprKind::FnApply(f, args) => format!("{}[{}]", show(f), list(args)),
            ExprKind::Field(e, f) => format!("{}.{}", show(e), f.text),
            ExprKind::Tuple(items) => format!("<<{}>>", list(items)),
            ExprKind::SetEnum(items) => format!("{{{}}}", list(items)),
            ExprKind::Exists(bounds, body) => format!("(E {} : {})", bounds.len(), show(body)),
            ExprKind::BoxAction(a, v) => format!("[{}]_{}", show(a), show(v)),
            ExprKind::AngleAction(a, v) => format!("<<{}>>_{}", show(a), show(v)),
            ExprKind::Fairness { strong, vars, action } => {
                format!("({} {} {})", if *strong { "SF" } else { "WF" }, show(vars), show(action))
            }
            ExprKind::Always(e) => format!("[]{}", show(e)),
            ExprKind::Eventually(e) => format!("<>{}", show(e)),
            ExprKind::Except(f, updates) => format!("(except {} {})", show(f), updates.len()),
            ExprKind::If(c, t, e) => format!("(if {} {} {})", show(c), show(t), show(e)),
            ExprKind::Let(items, body) => format!("(let {} {})", items.len(), show(body)),
            other => format!("{other:?}").chars().take(20).collect(),
        }
    }

    fn list(items: &[Expr]) -> String {
        items.iter().map(show).collect::<Vec<_>>().join(" ")
    }

    fn parse(source: &str) -> String {
        show(&parse_expr(source).unwrap())
    }

    #[test]
    fn precedence() {
        assert_eq!(parse("a + b * c = d"), "(= (+ a (* b c)) d)");
        assert_eq!(parse("x \\in S \\cup T"), "(\\in x (\\cup S T))");
        assert_eq!(parse("~ a = b /\\ c"), "(and (~ (= a b)) c)");
        assert_eq!(parse("-x^2 + 1"), "(+ (-. (^ x 2)) 1)");
        assert_eq!(parse("a => b => c"), "(=> a (=> b c))");
        assert_eq!(parse("f[x]' = r.a"), "(= f[x]' r.a)");
    }

    #[test]
    fn aligned_lists() {
        let source = "/\\ x = 1\n        /\\ \\/ a\n           \\/ b\n        /\\ c";
        assert_eq!(parse(source), "(and (= x 1) (or a b) c)");
    }

    #[test]
    fn an_item_ends_at_its_bullets_column() {
        let source = "\\/ /\\ a\n           /\\ b\n        \\/ c";
        assert_eq!(parse(source), "(or (and a b) c)");
    }

    #[test]
    fn brackets() {
        assert_eq!(parse("[][Next]_vars"), "[][Next]_vars");
        assert_eq!(parse("[f EXCEPT ![a] = 1, ![b].c = @ + 1]"), "(except f 2)");
        assert_eq!(parse("{<<1, 2>>, \"a\"}"), "{<<1 2>> \"a\"}");
        assert!(
            matches!(parse_expr("[x \\in S, y \\in T |-> x]").unwrap().kind, ExprKind::FnCons(ref b, _) if b.len() == 2)
        );
        assert!(
            matches!(parse_expr("[a |-> 1, b |-> 2]").unwrap().kind, ExprKind::Record(ref f) if f.len() == 2)
        );
        assert!(
            matches!(parse_expr("[a : S, b : T]").unwrap().kind, ExprKind::RecordSet(ref f) if f.len() == 2)
        );
        assert!(matches!(parse_expr("[S -> T]").unwrap().kind, ExprKind::FnSet(..)));
        assert!(matches!(parse_expr("{x \\in S : x > 1}").unwrap().kind, ExprKind::SetFilter(..)));
        assert!(matches!(parse_expr("{x + 1 : x \\in S}").unwrap().kind, ExprKind::SetMap(..)));
    }

    #[test]
    fn subscripts_take_no_arguments() {
        assert_eq!(
            parse("WF_vars(Next) /\\ SF_<<x, y>>(A(1))"),
            "(and (WF vars Next) (SF <<x y>> A(1)))"
        );
        assert_eq!(parse("WF_M!vars(A)"), "(WF M!vars A)");
        assert_eq!(parse("[][Next]_(x) /\\ <<A>>_v"), "(and [][Next]_x <<A>>_v)");
    }

    #[test]
    fn operators_are_arguments() {
        assert_eq!(parse("F(+, 0, \\intersect, -.)"), "F(+ 0 \\cap -.)");
        assert_eq!(parse("F(-, 1) - F(x, -1)"), "(- F(- 1) F(x (-. 1)))");
    }

    #[test]
    fn labels_name_an_expression() {
        let source = "\\/ UP:: x' = 1\n        \\/ lab(p, q) :: y";
        assert_eq!(parse(source), "(or (UP:: (= x' 1)) (lab:: y))");
    }

    #[test]
    fn selectors() {
        assert_eq!(
            parse("Init!1 /\\ M!Op(a)!2 /\\ A!: /\\ I!(1, 2)!<"),
            "(and Init!1 M!Op(a)!2 A!: I!(1 2)!<)"
        );
    }

    #[test]
    fn a_chain_of_products_is_one_product() {
        assert_eq!(parse("A \\X B \\X C"), "(X A B C)");
        assert_eq!(parse("(A \\X B) \\X C"), "(X (X A B) C)");
        assert_eq!(parse("a /\\ b /\\ (c /\\ d)"), "(and a b (and c d))");
    }

    fn definitions(module: &Module) -> Vec<(String, usize)> {
        module
            .units
            .iter()
            .filter_map(|unit| match unit {
                Unit::Definition(Definition {
                    name,
                    kind: DefinitionKind::Operator { params, .. },
                    ..
                }) => Some((name.text.clone(), params.len())),
                Unit::Definition(d) => Some((d.name.text.clone(), 0)),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn operators_defined_by_their_symbols() {
        let source = "---- MODULE 2PC ----\n\
            L^+ == L\n\
            -. a == 0 - a\n\
            B1 (+) B2 == B1\n\
            1aMessage == LET G(_+_, -. _, x) == x IN G(+, -., 1)\n\
            ====";
        let module = parse_module(source).unwrap();
        assert_eq!(module.name.text, "2PC");
        let expected = [("^+", 1), ("-.", 1), ("\\oplus", 2), ("1aMessage", 0)];
        let expected: Vec<_> = expected.iter().map(|(n, a)| (n.to_string(), *a)).collect();
        assert_eq!(definitions(&module), expected);
        let Some(Unit::Definition(Definition {
            kind: DefinitionKind::Operator { body, .. }, ..
        })) = module.units.get(3)
        else {
            panic!("1aMessage is an operator")
        };
        let ExprKind::Let(items, _) = &body.kind else { panic!("a LET") };
        let LetItem::Definition(Definition {
            kind: DefinitionKind::Operator { params, .. }, ..
        }) = &items[0]
        else {
            panic!("G is an operator")
        };
        let params: Vec<_> = params.iter().map(|p| (p.name.text.as_str(), p.arity)).collect();
        assert_eq!(params, [("+", 2), ("-.", 1), ("x", 0)]);
    }

    #[test]
    fn proofs_are_skipped_up_to_the_next_unit() {
        let source = "---- MODULE M ----\n\
            THEOREM T ==\n\
            ASSUME NEW x \\in S\n\
            PROVE  x = x\n\
            <1>1. DEFINE y == x\n\
            <1> QED BY DEF y\n\
            USE DEF Foo\n\
            Foo == 1\n\
            a ++ b == a\n\
            LEMMA L == TRUE OBVIOUS\n\
            ====";
        let module = parse_module(source).unwrap();
        let names: Vec<_> = definitions(&module).into_iter().map(|(name, _)| name).collect();
        assert_eq!(names, ["Foo", "++"]);
        assert!(matches!(&module.units[0], Unit::Theorem { name: Some(n), .. } if n.text == "T"));
        assert!(
            matches!(module.units.last(), Some(Unit::Theorem { name: Some(n), .. }) if n.text == "L")
        );
    }

    #[test]
    fn a_named_theorem_keeps_a_statement_that_is_an_expression() {
        let source = "---- MODULE M ----\n\
            THEOREM T1 == \\A x \\in Nat: Even(x+x)\n\
            <1>a TAKE x \\in Nat\n\
            <1>1 \\A z \\in Nat : Even(z) \\/ Odd(z) BY DEF Even, Odd\n\
            <1> QED BY <1>1\n\
            THEOREM Seq == ASSUME NEW x PROVE x = x\n\
            LEMMA L == TRUE OBVIOUS\n\
            THEOREM Long == /\\ 1 < 2\n\
            \x20             /\\ 2 > 1\n\
            BY SMT\n\
            THEOREM 1 = 1\n\
            ====";
        let module = parse_module(source).unwrap();
        let kept: Vec<(&str, bool)> = module
            .units
            .iter()
            .filter_map(|unit| match unit {
                Unit::Theorem { name, body, .. } => {
                    Some((name.as_ref().map_or("-", |n| n.text.as_str()), body.is_some()))
                }
                _ => None,
            })
            .collect();
        assert_eq!(kept, [("T1", true), ("Seq", false), ("L", true), ("Long", true), ("-", false)]);
    }

    #[test]
    fn modules() {
        let source = r#"
------------------------------- MODULE TwoPhase -----------------------------
EXTENDS Naturals
CONSTANT RM \* The set of resource managers
VARIABLES rmState, msgs
Message == [type : {"Prepared"}, rm : RM]  \cup  [type : {"Commit", "Abort"}]
TPInit ==
  /\ rmState = [rm \in RM |-> "working"]
  /\ msgs = {}
RMPrepare(rm) ==
  /\ rmState[rm] = "working"
  /\ rmState' = [rmState EXCEPT ![rm] = "prepared"]
  /\ UNCHANGED <<msgs>>
Max[T \in SUBSET RM] == IF T = {} THEN 0 ELSE 1
TPSpec == TPInit /\ [][\E rm \in RM : RMPrepare(rm)]_<<rmState, msgs>>
THEOREM TPSpec => []TPTypeOK
<1>1. QED
-----------------------------------------------------------------------------
TC == INSTANCE TCommit
=============================================================================
"#;
        let module = parse_module(source).unwrap();
        assert_eq!(module.name.text, "TwoPhase");
        assert_eq!(module.extends[0].text, "Naturals");
        let names: Vec<String> = module
            .units
            .iter()
            .filter_map(|u| match u {
                Unit::Definition(d) => Some(d.name.text.clone()),
                _ => None,
            })
            .collect();
        assert_eq!(names, ["Message", "TPInit", "RMPrepare", "Max", "TPSpec", "TC"]);
    }
}
