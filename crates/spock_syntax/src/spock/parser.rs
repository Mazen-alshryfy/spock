//! `.spock` tokens to the tree TLA+ parses to (RFD0003).
//!
//! Operators are parsed by precedence (a Pratt parser) with the levels of RFD0003's table. A
//! newline ends an item of a block unless the next line starts with a binary operator; inside
//! parentheses, brackets and set braces newlines are whitespace.

use super::lexer::{LexError, Tok, Token, lex};
use crate::{
    ast::*,
    cfg::{CfgValue, Config, ConstantBinding, ConstantRhs},
    parser::{Assoc, ParseError, as_bound, infix, is_postfix},
    span::Span,
};

type Result<T> = std::result::Result<T, ParseError>;

impl From<LexError> for ParseError {
    fn from(err: LexError) -> Self {
        Self { message: err.message, span: err.span }
    }
}

/// Parses a `.spock` file: its modules, the spec's first.
pub fn parse_spock(source: &str) -> Result<Vec<Module>> {
    let tokens = lex(source)?;
    let mut parser = Parser { tokens: &tokens, pos: 0, lines: vec![true] };
    parser.file()
}

/// Parses a single `.spock` expression, for tests and tools.
pub fn parse_spock_expr(source: &str) -> Result<Expr> {
    let tokens = lex(source)?;
    let mut parser = Parser { tokens: &tokens, pos: 0, lines: vec![false] };
    let expr = parser.expr()?;
    if *parser.peek() != Tok::Eof {
        return parser.error("expected the end of the expression");
    }
    Ok(expr)
}

/// How an infix operator builds its node.
#[derive(Clone, Copy)]
pub(crate) enum Infix {
    Op(&'static str),
    And,
    Or,
    Times,
    FnSet,
}

/// The infix operator a token starts, its level and grouping (RFD0003, Expressions). `not`
/// is `not in` when `in` follows.
pub(crate) fn spock_infix(tok: &Tok, next: &Tok) -> Option<(Infix, u8, Assoc)> {
    use Assoc::*;
    let op = |name, level, assoc| Some((Infix::Op(name), level, assoc));
    match tok {
        Tok::Punct(p) => match *p {
            "=>" => op("=>", 2, Right),
            "<=>" => op("<=>", 4, None),
            "~>" => op("~>", 4, None),
            "-+->" => op("-+->", 4, None),
            "==" | "=" => op("=", 10, None),
            "!=" => op("#", 10, None),
            "<" => op("<", 10, None),
            ">" => op(">", 10, None),
            "<=" => op("<=", 10, None),
            ">=" => op(">=", 10, None),
            "->" => Some((Infix::FnSet, 11, Right)),
            "@@" => op("@@", 12, Left),
            ":>" => op(":>", 14, None),
            "|" => op("\\cup", 16, Left),
            "&" => op("\\cap", 16, Left),
            "\\" => op("\\", 16, None),
            ".." => op("..", 18, None),
            "+" => op("+", 20, Left),
            "-" => op("-", 20, Left),
            "++" => op("\\o", 20, Left),
            "*" => op("*", 26, Left),
            "/" => op("\\div", 26, Left),
            "%" => op("%", 26, Left),
            "^" => op("^", 28, None),
            _ => Option::None,
        },
        Tok::Keyword(k) => match *k {
            "or" => Some((Infix::Or, 6, Left)),
            "and" => Some((Infix::And, 8, Left)),
            "in" => op("\\in", 10, None),
            "not" if *next == Tok::Keyword("in") => op("\\notin", 10, None),
            "subseteq" => op("\\subseteq", 10, None),
            "supseteq" => op("\\supseteq", 10, None),
            "times" => Some((Infix::Times, 20, Left)),
            _ => Option::None,
        },
        Tok::Symbol(s) => infix(s).map(|(level, assoc)| (Infix::Op(s), level * 2, assoc)),
        _ => Option::None,
    }
}

/// Postfix forms bind tighter than any infix operator.
pub(crate) const POSTFIX: u8 = 30;

/// The operand levels of prefix operators.
pub(crate) const NOT_OPERAND: u8 = 10;
pub(crate) const MINUS_OPERAND: u8 = 26;
pub(crate) const DOMAIN_OPERAND: u8 = 20;
pub(crate) const UNION_OPERAND: u8 = 18;
pub(crate) const TEMPORAL_OPERAND: u8 = 10;
/// A `case` guard is parsed above `=>`, which separates it from its value.
pub(crate) const CASE_GUARD: u8 = 3;

/// The words that start a model's items, when no `=`, `!` or `(` follows them.
const MODEL_WORDS: &[&str] = &[
    "spec",
    "check",
    "allow",
    "constraint",
    "action_constraint",
    "symmetry",
    "view",
    "alias",
    "postcondition",
    "experimental",
    "no",
];

struct Parser<'t> {
    tokens: &'t [Token],
    pos: usize,
    /// Whether a newline ends an item here: true in blocks, false in brackets. Innermost last.
    lines: Vec<bool>,
}

/// A module header, `module Name`, met while parsing another module: the next module.
struct Header {
    name: Name,
    start: Span,
}

impl<'t> Parser<'t> {
    // ---- tokens ----

    fn token(&self) -> &'t Token {
        &self.tokens[self.pos.min(self.tokens.len() - 1)]
    }

    fn peek(&self) -> &'t Tok {
        &self.token().tok
    }

    fn peek_at(&self, ahead: usize) -> &'t Tok {
        &self.tokens[(self.pos + ahead).min(self.tokens.len() - 1)].tok
    }

    fn bump(&mut self) -> &'t Token {
        let token = self.token();
        if self.pos < self.tokens.len() - 1 {
            self.pos += 1;
        }
        token
    }

    fn last_end(&self) -> u32 {
        self.tokens[self.pos.saturating_sub(1)].span.end
    }

    fn span_from(&self, start: Span) -> Span {
        Span { start: start.start, end: self.last_end().max(start.end) }
    }

    fn at(&self, punct: &str) -> bool {
        matches!(self.peek(), Tok::Punct(p) if *p == punct)
    }

    fn at_keyword(&self, keyword: &str) -> bool {
        matches!(self.peek(), Tok::Keyword(k) if *k == keyword)
    }

    fn eat(&mut self, punct: &str) -> bool {
        let at = self.at(punct);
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
        let token = self.token();
        let found = match &token.tok {
            Tok::Ident(name) => format!("`{name}`"),
            Tok::Escaped(name) => format!("`{name}`"),
            Tok::Symbol(s) => format!("`{s}`"),
            Tok::Number(n) => format!("`{n}`"),
            Tok::String(s) => format!("\"{s}\""),
            Tok::Keyword(k) => format!("`{k}`"),
            Tok::Punct(p) => format!("`{p}`"),
            Tok::Eof => "the end of the file".into(),
        };
        Err(ParseError { message: format!("{}, found {found}", message.into()), span: token.span })
    }

    fn expect(&mut self, punct: &str) -> Result<Span> {
        if self.at(punct) {
            Ok(self.bump().span)
        } else {
            self.error(format!("expected `{punct}`"))
        }
    }

    fn expect_keyword(&mut self, keyword: &str) -> Result<Span> {
        if self.at_keyword(keyword) {
            Ok(self.bump().span)
        } else {
            self.error(format!("expected `{keyword}`"))
        }
    }

    fn at_name(&self) -> bool {
        matches!(self.peek(), Tok::Ident(_) | Tok::Escaped(_))
    }

    fn name(&mut self) -> Result<Name> {
        match self.peek() {
            Tok::Ident(text) | Tok::Escaped(text) => {
                let span = self.bump().span;
                Ok(Name { text: text.clone(), span })
            }
            _ => self.error("expected a name"),
        }
    }

    /// A name, or an operator in backticks.
    fn name_or_symbol(&mut self) -> Result<Name> {
        if let Tok::Symbol(symbol) = self.peek() {
            let span = self.bump().span;
            return Ok(Name { text: (*symbol).to_string(), span });
        }
        self.name()
    }

    /// A record field's name: any word, keywords included.
    fn field_name(&mut self) -> Result<Name> {
        match self.peek() {
            Tok::Ident(text) | Tok::Escaped(text) => {
                let span = self.bump().span;
                Ok(Name { text: text.clone(), span })
            }
            Tok::Keyword(keyword) => {
                let span = self.bump().span;
                Ok(Name { text: (*keyword).to_string(), span })
            }
            Tok::Number(n) => {
                let span = self.bump().span;
                Ok(Name { text: n.to_string(), span })
            }
            _ => self.error("expected a field name"),
        }
    }

    fn at_field(&self) -> bool {
        matches!(self.peek(), Tok::Ident(_) | Tok::Escaped(_) | Tok::Keyword(_))
            && matches!(self.peek_at(1), Tok::Punct(":"))
    }

    /// Runs `f` with newlines as whitespace (`lines` false) or as separators (true).
    fn nested<T>(&mut self, lines: bool, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        self.lines.push(lines);
        let result = f(self);
        self.lines.pop();
        result
    }

    /// Whether a newline before the next token ends the expression being parsed.
    fn line_ends(&self) -> bool {
        self.token().newline_before && self.lines.last().copied().unwrap_or(false)
    }

    fn comma_list<T>(&mut self, mut item: impl FnMut(&mut Self) -> Result<T>) -> Result<Vec<T>> {
        let mut items = vec![item(self)?];
        while self.eat(",") {
            items.push(item(self)?);
        }
        Ok(items)
    }

    /// The items of a block, after its `{`, to its `}`: separated by commas or newlines.
    fn block_items<T>(&mut self, mut item: impl FnMut(&mut Self) -> Result<T>) -> Result<Vec<T>> {
        self.nested(true, |p| {
            let mut items = Vec::new();
            loop {
                if p.eat("}") {
                    return Ok(items);
                }
                items.push(item(p)?);
                if p.eat(",") || p.at("}") || p.token().newline_before {
                    continue;
                }
                return p.error("expected a new line, `,` or `}`");
            }
        })
    }

    /// `{ e, e, ... }`: a conjunction, after the `{`.
    fn block(&mut self, start: Span) -> Result<Expr> {
        let items = self.block_items(Self::expr)?;
        Ok(Expr::new(ExprKind::And(items), self.span_from(start)))
    }

    // ---- modules ----

    fn file(&mut self) -> Result<Vec<Module>> {
        let start = self.expect_keyword("module")?;
        let mut header = Header { name: self.name()?, start };
        let mut modules = Vec::new();
        loop {
            let (module, next) = self.module_body(header)?;
            modules.push(module);
            match next {
                Some(next) => header = next,
                None => return Ok(modules),
            }
        }
    }

    /// A top-level module's items, up to the end of the file or the next module's header.
    fn module_body(&mut self, header: Header) -> Result<(Module, Option<Header>)> {
        let mut extends = self.extends()?;
        let mut units = Vec::new();
        loop {
            if *self.peek() == Tok::Eof {
                let span = self.span_from(header.start);
                return Ok((Module { name: header.name, extends, units, span }, None));
            }
            if self.at_keyword("module") && !self.nested_module_follows() {
                let span = self.span_from(header.start);
                let start = self.bump().span;
                let next = Header { name: self.name()?, start };
                return Ok((Module { name: header.name, extends, units, span }, Some(next)));
            }
            if self.at_keyword("extends") && units.is_empty() && extends.is_empty() {
                extends = self.extends()?;
            } else {
                units.push(self.unit()?);
            }
            self.item_end()?;
        }
    }

    /// Whether the `module` under the cursor starts a nested module: `module Name {`.
    fn nested_module_follows(&self) -> bool {
        matches!(self.peek_at(2), Tok::Punct("{"))
    }

    fn extends(&mut self) -> Result<Vec<Name>> {
        if self.eat_keyword("extends") { self.comma_list(Self::name) } else { Ok(Vec::new()) }
    }

    /// What may follow an item of a module or a model: a newline, `,`, `}` or the end.
    fn item_end(&mut self) -> Result<()> {
        if self.eat(",") || self.at("}") || *self.peek() == Tok::Eof || self.token().newline_before
        {
            return Ok(());
        }
        self.error("expected a new line after the item")
    }

    fn unit(&mut self) -> Result<Unit> {
        let start = self.token().span;
        let local = self.eat_keyword("local");
        match self.peek() {
            Tok::Keyword("const") if !local => {
                self.bump();
                Ok(Unit::Constants(self.comma_list(Self::op_decl)?))
            }
            Tok::Keyword("var") if !local => {
                self.bump();
                Ok(Unit::Variables(self.comma_list(|p| {
                    let name = p.name()?;
                    let ty = if p.eat(":") { Some(p.ty()?) } else { None };
                    Ok(VarDecl { name, ty })
                })?))
            }
            Tok::Keyword("recursive") if !local => {
                self.bump();
                Ok(Unit::Recursive(self.comma_list(Self::op_decl)?))
            }
            Tok::Keyword("instance") => {
                self.bump();
                self.instance_item(local, start).map(|item| match item {
                    InstanceItem::Unnamed(instance) => Unit::Instance(instance),
                    InstanceItem::Named(def) => Unit::Definition(def),
                })
            }
            Tok::Keyword("assume") if !local => {
                self.bump();
                let name = self.statement_name();
                Ok(Unit::Assume { name, body: self.expr()? })
            }
            Tok::Keyword("theorem") if !local => {
                self.bump();
                let name = if self.at_name() && !self.token().newline_before {
                    Some(self.name()?)
                } else {
                    None
                };
                let body = if name.is_some() && self.eat("=") { Some(self.expr()?) } else { None };
                Ok(Unit::Theorem { name, body, span: self.span_from(start) })
            }
            Tok::Keyword("module") if !local => {
                self.bump();
                let name = self.name()?;
                self.expect("{")?;
                let mut extends = Vec::new();
                let units = self.nested(true, |p| {
                    let mut units = Vec::new();
                    loop {
                        if p.eat("}") {
                            return Ok(units);
                        }
                        if p.at_keyword("extends") && units.is_empty() && extends.is_empty() {
                            extends = p.extends()?;
                        } else {
                            units.push(p.unit()?);
                        }
                        p.item_end()?;
                    }
                })?;
                Ok(Unit::Module(Module { name, extends, units, span: self.span_from(start) }))
            }
            Tok::Keyword("model") if !local => {
                self.bump();
                let name = self.name()?;
                self.expect("{")?;
                let config = self.model_body(&name)?;
                Ok(Unit::Model(Box::new(ModelDecl { name, config, span: self.span_from(start) })))
            }
            Tok::Keyword(
                kw @ ("def" | "action" | "invariant" | "property" | "type" | "init" | "next"),
            ) => {
                let keyword = self.bump().span;
                let mut def = self.definition(local, Some((kw, keyword)))?;
                def.span = self.span_from(start);
                Ok(Unit::Definition(def))
            }
            _ => self.error("expected a declaration, a definition or a model"),
        }
    }

    /// `Name =` before an assumption's statement.
    fn statement_name(&mut self) -> Option<Name> {
        if self.at_name() && matches!(self.peek_at(1), Tok::Punct("=")) {
            let name = self.name().ok();
            self.bump();
            name
        } else {
            None
        }
    }

    /// A declared constant or parameter: `c`, `c: T`, `F(_, _)`, or an operator in backticks.
    fn op_decl(&mut self) -> Result<OpDecl> {
        if let Tok::Symbol(symbol) = self.peek() {
            let span = self.bump().span;
            let arity = if is_postfix(symbol) || *symbol == "-." || *symbol == "~" { 1 } else { 2 };
            return Ok(OpDecl::new(Name { text: (*symbol).to_string(), span }, arity));
        }
        let name = self.name()?;
        let mut arity = 0;
        if self.eat("(") {
            arity = self.nested(false, |p| p.comma_list(|p| p.expect("_")))?.len();
            self.expect(")")?;
        }
        let ty = if arity == 0 && self.eat(":") { Some(self.ty()?) } else { None };
        Ok(OpDecl { name, arity, ty })
    }

    /// A definition, after its keyword: `Name(params) = e`, `Name(params) { block }`,
    /// `f[x in S] = e`, or after `init` or `next` with no name, the definition `Init` or `Next`.
    fn definition(&mut self, local: bool, keyword: Option<(&str, Span)>) -> Result<Definition> {
        let start = self.token().span;
        let name = match keyword {
            Some((kw @ ("init" | "next"), span)) if self.at("=") || self.at("{") => {
                let text = if kw == "init" { "Init" } else { "Next" };
                Name { text: text.into(), span }
            }
            _ => self.name_or_symbol()?,
        };
        let is_type = matches!(keyword, Some(("type", _)));
        let kind = if self.eat("[") {
            let bounds = self.nested(false, |p| p.bounds(false))?;
            self.expect("]")?;
            DefinitionKind::Function { bounds, body: self.definition_body(false)? }
        } else {
            let mut params = Vec::new();
            if self.eat("(") {
                params = self.nested(false, |p| p.comma_list(Self::op_decl))?;
                self.expect(")")?;
            }
            DefinitionKind::Operator { params, body: self.definition_body(is_type)? }
        };
        Ok(Definition { local, name, kind, span: self.span_from(start) })
    }

    fn definition_body(&mut self, is_type: bool) -> Result<Expr> {
        if self.at("{") {
            let start = self.bump().span;
            return self.block(start);
        }
        self.expect("=")?;
        if is_type { self.ty() } else { self.expr() }
    }

    /// After `instance`: `Module`, `Module(a = e)`, or `Name(params) = Module(a = e)`.
    fn instance_item(&mut self, local: bool, start: Span) -> Result<InstanceItem> {
        let first = self.name()?;
        let substitutions_follow = self.at("(")
            && matches!(self.peek_at(1), Tok::Ident(_) | Tok::Escaped(_) | Tok::Symbol(_))
            && matches!(self.peek_at(2), Tok::Punct("="));
        if !self.at("=") && !(self.at("(") && !substitutions_follow) {
            let substitutions = self.substitutions()?;
            let span = self.span_from(start);
            return Ok(InstanceItem::Unnamed(Instance {
                local,
                module: first,
                substitutions,
                span,
            }));
        }
        let mut params = Vec::new();
        if self.eat("(") {
            params = self.nested(false, |p| p.comma_list(Self::op_decl))?;
            self.expect(")")?;
        }
        self.expect("=")?;
        let instance_start = self.token().span;
        let module = self.name()?;
        let substitutions = self.substitutions()?;
        let instance =
            Instance { local, module, substitutions, span: self.span_from(instance_start) };
        Ok(InstanceItem::Named(Definition {
            local,
            name: first,
            kind: DefinitionKind::Instance { params, instance },
            span: self.span_from(start),
        }))
    }

    /// `(a = e, b = f)` after an instantiated module's name, if there.
    fn substitutions(&mut self) -> Result<Vec<(Name, Expr)>> {
        if !self.eat("(") {
            return Ok(Vec::new());
        }
        let substitutions = self.nested(false, |p| {
            p.comma_list(|p| {
                let name = p.name_or_symbol()?;
                p.expect("=")?;
                Ok((name, p.expr()?))
            })
        })?;
        self.expect(")")?;
        Ok(substitutions)
    }

    // ---- models ----

    /// A model's items, after its `{`, to its `}`.
    fn model_body(&mut self, model: &Name) -> Result<Config> {
        let mut config = Config::default();
        let mut no_behavior = false;
        self.nested(true, |p| {
            loop {
                if p.eat("}") {
                    return Ok(());
                }
                p.model_item(&mut config, &mut no_behavior)?;
                p.item_end()?;
            }
        })?;
        // `init` and `next` default to `Init` and `Next`, unless the model names a `spec` or
        // says `no behavior`.
        if !no_behavior && config.specification.is_none() {
            let default = |text: &str| Name { text: text.into(), span: model.span };
            config.init.get_or_insert_with(|| default("Init"));
            config.next.get_or_insert_with(|| default("Next"));
        }
        Ok(config)
    }

    fn model_item(&mut self, config: &mut Config, no_behavior: &mut bool) -> Result<()> {
        let binding_follows = matches!(self.peek_at(1), Tok::Punct("=" | "!" | "("));
        let word = match self.peek() {
            Tok::Ident(word) if !binding_follows && MODEL_WORDS.contains(&word.as_str()) => {
                word.as_str()
            }
            Tok::Keyword(k @ ("init" | "next" | "property")) => k,
            _ => {
                config.constants.push(self.binding()?);
                return Ok(());
            }
        };
        let span = self.bump().span;
        let once = |slot: &mut Option<Name>, name: Name| -> Result<()> {
            if slot.is_some() {
                return Err(ParseError { message: format!("`{word}` appears twice"), span });
            }
            *slot = Some(name);
            Ok(())
        };
        match word {
            "init" => once(&mut config.init, self.name()?)?,
            "next" => once(&mut config.next, self.name()?)?,
            "spec" => once(&mut config.specification, self.name()?)?,
            "symmetry" => once(&mut config.symmetry, self.name()?)?,
            "view" => once(&mut config.view, self.name()?)?,
            "alias" => once(&mut config.alias, self.name()?)?,
            "check" if matches!(self.peek(), Tok::Ident(w) if w == "deadlock") => {
                self.bump();
                config.check_deadlock = Some(true);
            }
            "allow" => {
                match self.peek() {
                    Tok::Ident(w) if w == "deadlock" => self.bump(),
                    _ => return self.error("expected `deadlock`"),
                };
                config.check_deadlock = Some(false);
            }
            "no" => {
                match self.peek() {
                    Tok::Ident(w) if w == "behavior" => self.bump(),
                    _ => return self.error("expected `behavior`"),
                };
                *no_behavior = true;
            }
            "check" => config.invariants.extend(self.comma_list(Self::name)?),
            "property" => config.properties.extend(self.comma_list(Self::name)?),
            "constraint" => config.constraints.extend(self.comma_list(Self::name)?),
            "action_constraint" => config.action_constraints.extend(self.comma_list(Self::name)?),
            "postcondition" => config.postconditions.extend(self.comma_list(Self::name)?),
            "experimental" => {
                let section = self.name()?;
                let names = self.comma_list(Self::name)?;
                config.experimental.push((section, names));
            }
            _ => unreachable!("a model word"),
        }
        Ok(())
    }

    /// `N = 3`, `N = Def`, `F(1, 2) = v`, `I!N = v`, each maybe followed by `in Module`.
    fn binding(&mut self) -> Result<ConstantBinding> {
        let mut instances = Vec::new();
        let mut name = self.name()?;
        while self.eat("!") {
            instances.push(std::mem::replace(&mut name, self.name()?));
        }
        let mut args = Vec::new();
        if self.eat("(") {
            args = self.nested(false, |p| p.comma_list(Self::value))?;
            self.expect(")")?;
        }
        self.expect("=")?;
        let rhs = if args.is_empty() && self.at_name() {
            ConstantRhs::Substitution(self.name()?)
        } else {
            ConstantRhs::Value { args, value: self.value()? }
        };
        let module = if self.eat_keyword("in") { Some(self.name()?) } else { None };
        Ok(ConstantBinding { instances, name, module, rhs })
    }

    /// A model's value: a number, string, boolean, `:model_value`, or a set of them.
    fn value(&mut self) -> Result<CfgValue> {
        match self.peek().clone() {
            Tok::Number(n) => {
                self.bump();
                Ok(CfgValue::Number(n))
            }
            Tok::Punct("-") if matches!(self.peek_at(1), Tok::Number(_)) => {
                self.bump();
                let Tok::Number(n) = self.bump().tok else { unreachable!() };
                Ok(CfgValue::Number(-n))
            }
            Tok::String(s) => {
                self.bump();
                Ok(CfgValue::String(s))
            }
            Tok::Keyword("true") => {
                self.bump();
                Ok(CfgValue::Bool(true))
            }
            Tok::Keyword("false") => {
                self.bump();
                Ok(CfgValue::Bool(false))
            }
            Tok::Punct(":") => {
                self.bump();
                let token = self.token();
                if token.space_before {
                    return self.error("expected a model value's name right after `:`");
                }
                let name = match &token.tok {
                    Tok::Ident(w) | Tok::Escaped(w) => w.clone(),
                    Tok::Keyword(k) => k.to_string(),
                    _ => return self.error("expected a model value's name"),
                };
                self.bump();
                Ok(CfgValue::ModelValue(name))
            }
            Tok::Punct("{") => {
                self.bump();
                let items = self.nested(false, |p| {
                    if p.at("}") { Ok(Vec::new()) } else { p.comma_list(Self::value) }
                })?;
                self.expect("}")?;
                Ok(CfgValue::Set(items))
            }
            _ => self
                .error("expected a value: a number, a string, `true`, `false`, `:name` or a set"),
        }
    }

    // ---- types ----

    /// A type: an expression whose literals are their singleton sets and whose `{f: T}` is a
    /// set of records (RFD0003, Types).
    fn ty(&mut self) -> Result<Expr> {
        Ok(typify(self.expr()?))
    }

    // ---- expressions ----

    fn expr(&mut self) -> Result<Expr> {
        self.expr_bp(0)
    }

    fn expr_bp(&mut self, min: u8) -> Result<Expr> {
        let mut lhs = self.prefix()?;
        loop {
            let start = lhs.span;
            let token = self.token();
            // A line may start with a native binary operator, which continues the item. An
            // operator in backticks starts a definition there: `` `+`(a, b) = ... ``.
            let continues = (spock_infix(&token.tok, self.peek_at(1)).is_some()
                && !matches!(token.tok, Tok::Symbol(_)))
                || matches!(token.tok, Tok::Punct("'") | Tok::Keyword("with"));
            if self.line_ends() && !continues {
                break;
            }
            match &token.tok {
                Tok::Punct("'") => {
                    self.bump();
                    lhs = Expr::new(ExprKind::Prime(Box::new(lhs)), self.span_from(start));
                }
                Tok::Symbol(s) if is_postfix(s) => {
                    self.bump();
                    lhs = Expr::new(ExprKind::Op(s, vec![lhs]), self.span_from(start));
                }
                Tok::Punct("[") => {
                    self.bump();
                    let args = self.nested(false, |p| p.comma_list(Self::expr))?;
                    self.expect("]")?;
                    lhs = Expr::new(ExprKind::FnApply(Box::new(lhs), args), self.span_from(start));
                }
                Tok::Punct(".") => {
                    self.bump();
                    let field = self.field_name()?;
                    lhs = Expr::new(ExprKind::Field(Box::new(lhs), field), self.span_from(start));
                }
                Tok::Keyword("with") => {
                    self.bump();
                    let updates = if self.eat("{") {
                        self.block_items(Self::except_update)?
                    } else {
                        vec![self.except_update()?]
                    };
                    lhs =
                        Expr::new(ExprKind::Except(Box::new(lhs), updates), self.span_from(start));
                }
                tok => {
                    let Some((infix, level, assoc)) = spock_infix(tok, self.peek_at(1)) else {
                        break;
                    };
                    if level < min {
                        break;
                    }
                    self.bump();
                    if matches!(infix, Infix::Op("\\notin")) {
                        self.bump();
                    }
                    let next = if assoc == Assoc::Right { level } else { level + 1 };
                    let rhs = self.expr_bp(next)?;
                    let kind = match infix {
                        Infix::Op(op) => ExprKind::Op(op, vec![lhs, rhs]),
                        Infix::FnSet => ExprKind::FnSet(Box::new(lhs), Box::new(rhs)),
                        Infix::And | Infix::Or | Infix::Times => {
                            let mut items = vec![lhs, rhs];
                            while self.token().tok == token.tok {
                                self.bump();
                                items.push(self.expr_bp(next)?);
                            }
                            match infix {
                                Infix::And => ExprKind::And(items),
                                Infix::Or => ExprKind::Or(items),
                                _ => ExprKind::Times(items),
                            }
                        }
                    };
                    lhs = Expr::new(kind, self.span_from(start));
                }
            }
        }
        Ok(lhs)
    }

    fn prefix(&mut self) -> Result<Expr> {
        let start = self.token().span;
        let kind = match self.peek().clone() {
            Tok::Number(n) => {
                self.bump();
                ExprKind::Number(n)
            }
            Tok::String(s) => {
                self.bump();
                ExprKind::String(s)
            }
            Tok::Keyword("true") => {
                self.bump();
                ExprKind::Bool(true)
            }
            Tok::Keyword("false") => {
                self.bump();
                ExprKind::Bool(false)
            }
            Tok::Ident(_) | Tok::Escaped(_) | Tok::Symbol(_) => {
                if let Some(labeled) = self.labeled()? {
                    return Ok(labeled);
                }
                return self.name_expr();
            }
            Tok::Punct("(") => {
                self.bump();
                let inner = self.nested(false, Self::expr)?;
                self.expect(")")?;
                return Ok(Expr::new(inner.kind, self.span_from(start)));
            }
            Tok::Punct("{") => return self.braces(),
            Tok::Punct("[") => return self.brackets(),
            Tok::Punct("<<") => {
                self.bump();
                let action = self.nested(false, Self::expr)?;
                self.expect(">>")?;
                self.expect("_")?;
                let vars = self.subscript()?;
                ExprKind::AngleAction(Box::new(action), Box::new(vars))
            }
            Tok::Punct("@") => {
                self.bump();
                ExprKind::At
            }
            Tok::Punct("-") => {
                self.bump();
                ExprKind::Op("-.", vec![self.expr_bp(MINUS_OPERAND)?])
            }
            Tok::Keyword("not") => {
                self.bump();
                ExprKind::Op("~", vec![self.expr_bp(NOT_OPERAND)?])
            }
            Tok::Keyword("domain") => {
                self.bump();
                ExprKind::Op("DOMAIN", vec![self.expr_bp(DOMAIN_OPERAND)?])
            }
            Tok::Keyword("union") => {
                self.bump();
                ExprKind::Op("UNION", vec![self.expr_bp(UNION_OPERAND)?])
            }
            Tok::Keyword("Set") => {
                self.bump();
                self.expect("[")?;
                let inner = self.nested(false, Self::expr)?;
                self.expect("]")?;
                ExprKind::Op("SUBSET", vec![inner])
            }
            Tok::Keyword("unchanged") => {
                self.bump();
                ExprKind::Unchanged(Box::new(self.expr_bp(TEMPORAL_OPERAND)?))
            }
            Tok::Keyword("enabled") => {
                self.bump();
                ExprKind::Enabled(Box::new(self.expr_bp(TEMPORAL_OPERAND)?))
            }
            Tok::Keyword("always") => {
                self.bump();
                ExprKind::Always(Box::new(self.expr_bp(TEMPORAL_OPERAND)?))
            }
            Tok::Keyword("eventually") => {
                self.bump();
                ExprKind::Eventually(Box::new(self.expr_bp(TEMPORAL_OPERAND)?))
            }
            Tok::Keyword(q @ ("all" | "any")) => {
                self.bump();
                let forall = q == "all";
                if self.eat("{") {
                    let items = self.block_items(Self::expr)?;
                    if forall { ExprKind::And(items) } else { ExprKind::Or(items) }
                } else if self.eat_keyword("var") {
                    let names = self.comma_list(Self::name)?;
                    self.expect(":")?;
                    let body = Box::new(self.expr()?);
                    ExprKind::TemporalQuantifier { forall, names, body }
                } else {
                    let bounds = self.bounds(true)?;
                    let body = if self.at("{") {
                        let block = self.bump().span;
                        self.block(block)?
                    } else {
                        self.expect(":")?;
                        self.expr()?
                    };
                    if forall {
                        ExprKind::Forall(bounds, Box::new(body))
                    } else {
                        ExprKind::Exists(bounds, Box::new(body))
                    }
                }
            }
            Tok::Keyword("choose") => {
                self.bump();
                let mut bounds = self.bounds(true)?;
                if bounds.len() != 1 {
                    return self.error("`choose` binds one variable");
                }
                self.expect(":")?;
                ExprKind::Choose(Box::new(bounds.remove(0)), Box::new(self.expr()?))
            }
            Tok::Keyword("if") => {
                self.bump();
                let cond = self.expr()?;
                self.expect_keyword("then")?;
                let then = self.expr()?;
                self.expect_keyword("else")?;
                let otherwise = self.expr()?;
                ExprKind::If(Box::new(cond), Box::new(then), Box::new(otherwise))
            }
            Tok::Keyword("case") => {
                self.bump();
                self.expect("{")?;
                let mut other = None;
                let arms = self.block_items(|p| {
                    if other.is_some() {
                        return p.error("`other` must be the last arm");
                    }
                    if p.eat_keyword("other") {
                        p.expect("=>")?;
                        other = Some(Box::new(p.expr()?));
                        return Ok(None);
                    }
                    let guard = p.expr_bp(CASE_GUARD)?;
                    p.expect("=>")?;
                    Ok(Some((guard, p.expr()?)))
                })?;
                ExprKind::Case(arms.into_iter().flatten().collect(), other)
            }
            Tok::Keyword("let") => {
                self.bump();
                self.expect("{")?;
                let items = self.block_items(Self::let_item)?;
                self.expect_keyword("in")?;
                ExprKind::Let(items, Box::new(self.expr()?))
            }
            Tok::Keyword("lambda") => {
                self.bump();
                let names = self.comma_list(Self::name)?;
                self.expect(":")?;
                ExprKind::Lambda(names, Box::new(self.expr()?))
            }
            Tok::Keyword(fairness @ ("WF_" | "SF_")) => {
                self.bump();
                let vars = Box::new(self.subscript()?);
                self.expect("(")?;
                let action = Box::new(self.nested(false, Self::expr)?);
                self.expect(")")?;
                ExprKind::Fairness { strong: fairness == "SF_", vars, action }
            }
            _ => return self.error("expected an expression"),
        };
        Ok(Expr::new(kind, self.span_from(start)))
    }

    fn let_item(&mut self) -> Result<LetItem> {
        let start = self.token().span;
        if self.eat_keyword("recursive") {
            return Ok(LetItem::Recursive(self.comma_list(Self::op_decl)?));
        }
        if self.eat_keyword("instance") {
            return match self.instance_item(false, start)? {
                InstanceItem::Named(def) => Ok(LetItem::Definition(def)),
                InstanceItem::Unnamed(_) => self.error("an instance in `let` needs a name"),
            };
        }
        Ok(LetItem::Definition(self.definition(false, None)?))
    }

    /// A name or an operator in backticks, possibly applied, then any `!` steps.
    fn name_expr(&mut self) -> Result<Expr> {
        let start = self.token().span;
        let (name, args) = self.name_step()?;
        if !self.at("!") {
            return Ok(Expr::new(ExprKind::Name(name, args), self.span_from(start)));
        }
        let mut path = vec![Step::Name(name, args)];
        while self.eat("!") {
            path.push(self.selector()?);
        }
        Ok(Expr::new(ExprKind::Qualified(path), self.span_from(start)))
    }

    fn name_step(&mut self) -> Result<(Name, Vec<Expr>)> {
        let name = self.name_or_symbol()?;
        let mut args = Vec::new();
        if self.at("(") && !self.line_ends() {
            self.bump();
            args = self.nested(false, |p| p.comma_list(Self::expr))?;
            self.expect(")")?;
        }
        Ok((name, args))
    }

    fn selector(&mut self) -> Result<Step> {
        let step = match self.peek() {
            Tok::Number(n) => Step::Nth(*n),
            Tok::Punct("<") => Step::Left,
            Tok::Punct(">") => Step::Right,
            Tok::Punct(":") => Step::Colon,
            Tok::Punct("@") => Step::At,
            Tok::Punct("(") => {
                self.bump();
                let args = self.nested(false, |p| p.comma_list(Self::expr))?;
                self.expect(")")?;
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

    /// `lab:: e` or `lab(x, y):: e`, if the next tokens are a label.
    fn labeled(&mut self) -> Result<Option<Expr>> {
        if !matches!(self.peek(), Tok::Ident(_) | Tok::Escaped(_)) {
            return Ok(None);
        }
        let is_label = match self.peek_at(1) {
            Tok::Punct("::") => true,
            Tok::Punct("(") => {
                let mut ahead = 2;
                loop {
                    if !matches!(self.peek_at(ahead), Tok::Ident(_) | Tok::Escaped(_)) {
                        break false;
                    }
                    match self.peek_at(ahead + 1) {
                        Tok::Punct(",") => ahead += 2,
                        Tok::Punct(")") => {
                            break matches!(self.peek_at(ahead + 2), Tok::Punct("::"));
                        }
                        _ => break false,
                    }
                }
            }
            _ => false,
        };
        if !is_label {
            return Ok(None);
        }
        let start = self.token().span;
        let name = self.name()?;
        let mut params = Vec::new();
        if self.eat("(") {
            params = self.comma_list(Self::name)?;
            self.expect(")")?;
        }
        self.expect("::")?;
        let body = self.expr()?;
        Ok(Some(Expr::new(ExprKind::Label(name, params, Box::new(body)), self.span_from(start))))
    }

    /// The subscript of `[A]_v`, `<<A>>_v`, `WF_v(A)`: a name, possibly qualified, a tuple, or
    /// an expression in parentheses.
    fn subscript(&mut self) -> Result<Expr> {
        let start = self.token().span;
        match self.peek() {
            Tok::Punct("[") => self.brackets(),
            Tok::Punct("(") => self.prefix(),
            Tok::Ident(_) | Tok::Escaped(_) => {
                let name = self.name()?;
                if !self.at("!") {
                    return Ok(Expr::new(ExprKind::Name(name, Vec::new()), self.span_from(start)));
                }
                let mut path = vec![Step::Name(name, Vec::new())];
                while self.eat("!") {
                    path.push(Step::Name(self.name()?, Vec::new()));
                }
                Ok(Expr::new(ExprKind::Qualified(path), self.span_from(start)))
            }
            _ => {
                self.error("expected a subscript: a name, a tuple, or an expression in parentheses")
            }
        }
    }

    /// One update of `with`: `[a][b].c = e`.
    fn except_update(&mut self) -> Result<ExceptUpdate> {
        let mut path = Vec::new();
        loop {
            if self.at("[") && (path.is_empty() || !self.line_ends()) {
                self.bump();
                let args = self.nested(false, |p| p.comma_list(Self::expr))?;
                self.expect("]")?;
                path.push(ExceptKey::Index(args));
            } else if self.eat(".") {
                path.push(ExceptKey::Field(self.field_name()?));
            } else {
                break;
            }
        }
        if path.is_empty() {
            return self.error("expected `[` or `.` to start an update");
        }
        self.expect("=")?;
        Ok(ExceptUpdate { path, value: self.expr()? })
    }

    /// Bound variables: `x in S, [y, z] in T, u, v in U`, or names with no set when
    /// `unbounded` allows it.
    fn bounds(&mut self, unbounded: bool) -> Result<Vec<Bound>> {
        let mut bounds = Vec::new();
        let mut pending: Vec<Name> = Vec::new();
        loop {
            if self.eat("[") {
                let names = self.comma_list(Self::name)?;
                self.expect("]")?;
                self.expect_keyword("in")?;
                let set = self.expr()?;
                bounds.push(Bound { pattern: Pattern::Tuple(names), set: Some(set) });
            } else {
                pending.push(self.name()?);
                if self.eat_keyword("in") {
                    let set = self.expr()?;
                    for name in pending.drain(..) {
                        bounds.push(Bound { pattern: Pattern::Name(name), set: Some(set.clone()) });
                    }
                }
            }
            if !self.eat(",") {
                break;
            }
        }
        if !pending.is_empty() {
            if !unbounded {
                return self.error("expected `in` and a set");
            }
            bounds.extend(
                pending.into_iter().map(|name| Bound { pattern: Pattern::Name(name), set: None }),
            );
        }
        Ok(bounds)
    }

    /// Whether the braces under the cursor build a function: `{ x, [y, z] -> e for ... }`.
    fn function_follows(&self) -> bool {
        let mut ahead = 0;
        loop {
            match self.peek_at(ahead) {
                Tok::Ident(_) | Tok::Escaped(_) => ahead += 1,
                Tok::Punct("[") => {
                    ahead += 1;
                    loop {
                        match self.peek_at(ahead) {
                            Tok::Ident(_) | Tok::Escaped(_) | Tok::Punct(",") => ahead += 1,
                            Tok::Punct("]") => break,
                            _ => return false,
                        }
                    }
                    ahead += 1;
                }
                _ => return false,
            }
            match self.peek_at(ahead) {
                Tok::Punct(",") => ahead += 1,
                Tok::Punct("->") => return true,
                _ => return false,
            }
        }
    }

    /// `{...}`: a set, a record, or a function.
    fn braces(&mut self) -> Result<Expr> {
        let start = self.expect("{")?;
        let function = self.function_follows();
        let kind = self.nested(false, |p| {
            if p.at("}") {
                return Ok(ExprKind::SetEnum(Vec::new()));
            }
            if function {
                let keys = p.comma_list(|p| {
                    if p.eat("[") {
                        let names = p.comma_list(Self::name)?;
                        p.expect("]")?;
                        Ok(Pattern::Tuple(names))
                    } else {
                        Ok(Pattern::Name(p.name()?))
                    }
                })?;
                p.expect("->")?;
                let value = p.expr()?;
                p.expect_keyword("for")?;
                let bounds = p.bounds(false)?;
                let names = |patterns: &mut dyn Iterator<Item = &Pattern>| -> Vec<String> {
                    patterns
                        .flat_map(|pattern| pattern.names().iter().map(|n| n.text.clone()))
                        .collect()
                };
                if names(&mut keys.iter()) != names(&mut bounds.iter().map(|b| &b.pattern)) {
                    return p.error("a function's keys must be its bound variables, in order");
                }
                return Ok(ExprKind::FnCons(bounds, Box::new(value)));
            }
            if p.at_field() {
                let mut fields = Vec::new();
                loop {
                    let name = p.field_name()?;
                    let value = if p.eat(":") {
                        p.expr()?
                    } else {
                        Expr::new(ExprKind::Name(name.clone(), Vec::new()), name.span)
                    };
                    fields.push((name, value));
                    if !p.eat(",") || p.at("}") {
                        break;
                    }
                }
                return Ok(ExprKind::Record(fields));
            }
            let first = p.expr()?;
            if p.eat_keyword("for") {
                return Ok(ExprKind::SetMap(Box::new(first), p.bounds(false)?));
            }
            if p.at_keyword("if") {
                let Some(bound) = as_bound(&first) else {
                    return p.error("a set filter starts `x in S if`");
                };
                p.bump();
                return Ok(ExprKind::SetFilter(Box::new(bound), Box::new(p.expr()?)));
            }
            let mut items = vec![first];
            while p.eat(",") {
                if p.at("}") {
                    break;
                }
                items.push(p.expr()?);
            }
            Ok(ExprKind::SetEnum(items))
        })?;
        self.expect("}")?;
        Ok(Expr::new(kind, self.span_from(start)))
    }

    /// `[...]`: a tuple, a set of records, or `[A]_v`.
    fn brackets(&mut self) -> Result<Expr> {
        let start = self.expect("[")?;
        let kind = self.nested(false, |p| {
            if p.at("]") {
                return Ok(ExprKind::Tuple(Vec::new()));
            }
            if p.at_field() {
                let fields = p.comma_list(|p| {
                    let name = p.field_name()?;
                    p.expect(":")?;
                    Ok((name, p.expr()?))
                })?;
                return Ok(ExprKind::RecordSet(fields));
            }
            let mut items = vec![p.expr()?];
            while p.eat(",") {
                if p.at("]") {
                    break;
                }
                items.push(p.expr()?);
            }
            Ok(ExprKind::Tuple(items))
        })?;
        self.expect("]")?;
        if self.at("_") && !self.token().space_before {
            let ExprKind::Tuple(mut items) = kind else {
                return self.error("`[A]_v` takes an action");
            };
            if items.len() != 1 {
                return self.error("`[A]_v` takes one action");
            }
            self.bump();
            let vars = self.subscript()?;
            let kind = ExprKind::BoxAction(Box::new(items.remove(0)), Box::new(vars));
            return Ok(Expr::new(kind, self.span_from(start)));
        }
        Ok(Expr::new(kind, self.span_from(start)))
    }
}

enum InstanceItem {
    Unnamed(Instance),
    Named(Definition),
}

/// Reads an expression as a type: at the positions a type can be, a literal is its singleton
/// set and a record is a set of records (RFD0003, Types).
pub fn typify(expr: Expr) -> Expr {
    let Expr { kind, span } = expr;
    let kind = match kind {
        literal @ (ExprKind::Number(_) | ExprKind::String(_) | ExprKind::Bool(_)) => {
            ExprKind::SetEnum(vec![Expr::new(literal, span)])
        }
        ExprKind::Record(fields) => {
            ExprKind::RecordSet(fields.into_iter().map(|(name, ty)| (name, typify(ty))).collect())
        }
        ExprKind::RecordSet(fields) => {
            ExprKind::RecordSet(fields.into_iter().map(|(name, ty)| (name, typify(ty))).collect())
        }
        ExprKind::Op(op @ ("\\cup" | "\\cap" | "\\" | "SUBSET"), args) => {
            ExprKind::Op(op, args.into_iter().map(typify).collect())
        }
        ExprKind::FnSet(domain, range) => {
            ExprKind::FnSet(Box::new(typify(*domain)), Box::new(typify(*range)))
        }
        ExprKind::Times(items) => ExprKind::Times(items.into_iter().map(typify).collect()),
        other => other,
    };
    Expr::new(kind, span)
}
