//! A tree to `.spock` source (RFD0003, The printer).
//!
//! The printer puts parentheses where the grammar needs them, by the parser's levels, so parsing
//! what it prints rebuilds the tree it was given, spans aside. Where several forms parse to the
//! same tree (a block or `a and b`, `=` or `==`, a definition's keyword), it chooses the one
//! that reads better.

use std::{cell::Cell, collections::HashSet};

use super::{
    lexer::is_plain_name,
    parser::{
        CASE_GUARD, DOMAIN_OPERAND, MINUS_OPERAND, NOT_OPERAND, POSTFIX, TEMPORAL_OPERAND,
        UNION_OPERAND,
    },
};
use crate::{
    ast::*,
    cfg::{CfgValue, Config, ConstantRhs},
    parser::{Assoc, OPERATOR_SYMBOLS, infix, is_postfix},
};

/// Prints modules as one `.spock` file, the spec's first.
pub fn print_spock(modules: &[Module]) -> String {
    let mut out = String::new();
    for (i, module) in modules.iter().enumerate() {
        if i > 0 {
            out.push('\n');
        }
        let printer = Printer::for_module(module);
        out.push_str(&format!("module {}\n", name(&module.name.text)));
        if !module.extends.is_empty() {
            out.push_str(&format!("extends {}\n", names(&module.extends)));
        }
        for unit in &module.units {
            out.push('\n');
            out.push_str(&printer.unit(unit, 0));
            out.push('\n');
        }
    }
    out
}

/// Prints an expression as `.spock`.
pub fn print_spock_expr(expr: &Expr) -> String {
    Printer::default().expr(expr, 0, true, 0)
}

/// Prints an expression as a `.spock` type, the way `var x: T` writes `T`.
pub fn print_spock_type(expr: &Expr) -> String {
    Printer::default().ty(expr, 0, true, 0)
}

/// How tightly a printed form binds: a level of the precedence table, or open on the right,
/// like `all x: P`, which takes everything after it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Prec {
    Level(u8),
    Open,
}

const ATOM: Prec = Prec::Level(100);

#[derive(Default)]
struct Printer {
    /// The module's variables: `x = e` in a block assigns them.
    vars: HashSet<String>,
    /// What the module's models check, which names the definitions' keywords.
    invariants: HashSet<String>,
    properties: HashSet<String>,
    /// The initial predicates and next-state relations the module's models name.
    inits: HashSet<String>,
    nexts: HashSet<String>,
    /// Whether the definition being printed primes no variable, as `Init` doesn't: then
    /// `x = e` assigns `x` there.
    initial: Cell<bool>,
}

fn pad(indent: usize) -> String {
    "  ".repeat(indent)
}

/// A name as `.spock` writes it: plain, or in backticks.
fn name(text: &str) -> String {
    if is_plain_name(text) { text.to_string() } else { format!("`{text}`") }
}

fn names(list: &[Name]) -> String {
    list.iter().map(|n| name(&n.text)).collect::<Vec<_>>().join(", ")
}

/// A name in a model, where `deadlock` and `behavior` follow `check`, `allow` and `no`.
fn model_name(text: &str) -> String {
    if matches!(text, "deadlock" | "behavior") { format!("`{text}`") } else { name(text) }
}

fn model_names(list: &[Name]) -> String {
    list.iter().map(|n| model_name(&n.text)).collect::<Vec<_>>().join(", ")
}

fn string(text: &str) -> String {
    let mut out = String::from("\"");
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\x0c' => out.push_str("\\f"),
            other => out.push(other),
        }
    }
    out.push('"');
    out
}

/// A binary operator's spelling, level and grouping.
fn binary(op: &str) -> (String, u8, Assoc) {
    use Assoc::*;
    let native = |s: &str, level, assoc| (s.to_string(), level, assoc);
    match op {
        "=>" => native("=>", 2, Right),
        "<=>" | "~>" | "-+->" => native(op, 4, None),
        "=" => native("==", 10, None),
        "#" => native("!=", 10, None),
        "<" | ">" | "<=" | ">=" => native(op, 10, None),
        "\\in" => native("in", 10, None),
        "\\notin" => native("not in", 10, None),
        "\\subseteq" => native("subseteq", 10, None),
        "\\supseteq" => native("supseteq", 10, None),
        "@@" => native("@@", 12, Left),
        ":>" => native(":>", 14, None),
        "\\cup" => native("|", 16, Left),
        "\\cap" => native("&", 16, Left),
        "\\" => native("\\", 16, None),
        ".." => native("..", 18, None),
        "+" => native("+", 20, Left),
        "-" => native("-", 20, Left),
        "\\o" => native("++", 20, Left),
        "*" => native("*", 26, Left),
        "\\div" => native("/", 26, Left),
        "%" => native("%", 26, Left),
        "^" => native("^", 28, None),
        _ => {
            let (level, assoc) = infix(op).unwrap_or((5, None));
            (format!("`{op}`"), level * 2, assoc)
        }
    }
}

/// A prefix operator's spelling and its operand's level.
fn prefix(op: &str) -> Option<(&'static str, u8)> {
    Some(match op {
        "~" => ("not ", NOT_OPERAND),
        "-." => ("-", MINUS_OPERAND),
        "DOMAIN" => ("domain ", DOMAIN_OPERAND),
        "UNION" => ("union ", UNION_OPERAND),
        _ => return Option::None,
    })
}

fn is_literal(expr: &Expr) -> bool {
    matches!(expr.kind, ExprKind::Number(_) | ExprKind::String(_) | ExprKind::Bool(_))
}

/// Whether `expr`, at a position a type can be, prints as a type: whether reading it back as a
/// type gives `expr` (RFD0003, Types).
pub fn type_printable(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Number(_) | ExprKind::String(_) | ExprKind::Bool(_) | ExprKind::Record(_) => {
            false
        }
        ExprKind::RecordSet(fields) => fields.iter().all(|(_, ty)| type_printable(ty)),
        ExprKind::Op("\\cup" | "\\cap" | "\\" | "SUBSET", args) => args.iter().all(type_printable),
        ExprKind::FnSet(domain, range) => type_printable(domain) && type_printable(range),
        ExprKind::Times(items) => items.iter().all(type_printable),
        _ => true,
    }
}

/// Whether a definition's body reads as a type, which `type` introduces.
fn reads_as_type(expr: &Expr) -> bool {
    let set_like = match &expr.kind {
        ExprKind::SetEnum(items) => !items.is_empty(),
        ExprKind::Op("\\cup" | "\\cap" | "\\" | "SUBSET" | "..", _) => true,
        ExprKind::FnSet(..) | ExprKind::RecordSet(_) | ExprKind::Times(_) => true,
        _ => false,
    };
    set_like && type_printable(expr)
}

/// Whether `expr` primes or frames a variable, outside the operators it calls.
fn mentions_primes(expr: &Expr) -> bool {
    let mut found = false;
    expr.walk(&mut |e| {
        found |= matches!(e.kind, ExprKind::Prime(_) | ExprKind::Unchanged(_));
    });
    found
}

/// A rough size, in nodes, to decide what fits on one line.
fn size(expr: &Expr) -> usize {
    let mut n = 0;
    expr.walk(&mut |_| n += 1);
    n
}

impl Printer {
    fn for_module(module: &Module) -> Self {
        let mut printer = Printer::default();
        for unit in &module.units {
            match unit {
                Unit::Variables(decls) => {
                    printer.vars.extend(decls.iter().map(|d| d.name.text.clone()))
                }
                Unit::Model(model) => {
                    let config = &model.config;
                    printer.invariants.extend(config.invariants.iter().map(|n| n.text.clone()));
                    printer.properties.extend(config.properties.iter().map(|n| n.text.clone()));
                    printer.inits.extend(config.init.iter().map(|n| n.text.clone()));
                    printer.nexts.extend(config.next.iter().map(|n| n.text.clone()));
                }
                _ => {}
            }
        }
        printer
    }

    // ---- units ----

    fn unit(&self, unit: &Unit, indent: usize) -> String {
        let at = pad(indent);
        match unit {
            Unit::Constants(decls) => format!("{at}const {}", self.decls(decls, indent)),
            Unit::Variables(decls) => {
                let decls: Vec<String> = decls
                    .iter()
                    .map(|d| match &d.ty {
                        Some(ty) => {
                            format!("{}: {}", name(&d.name.text), self.ty(ty, 0, true, indent))
                        }
                        None => name(&d.name.text),
                    })
                    .collect();
                // Typed variables take a line each.
                let separator = if decls.iter().any(|d| d.contains(':')) {
                    format!(",\n{at}    ")
                } else {
                    ", ".to_string()
                };
                format!("{at}var {}", decls.join(&separator))
            }
            Unit::Recursive(decls) => format!("{at}recursive {}", self.decls(decls, indent)),
            Unit::Definition(def) => format!("{at}{}", self.definition(def, indent, true)),
            Unit::Instance(instance) => format!("{at}{}", self.instance(instance, None, indent)),
            Unit::Assume { name: Some(n), body } => {
                format!("{at}assume {} = {}", name(&n.text), self.expr(body, 0, true, indent))
            }
            Unit::Assume { name: None, body } => {
                format!("{at}assume {}", self.expr(body, 0, true, indent))
            }
            Unit::Theorem { name: None, .. } => format!("{at}theorem"),
            Unit::Theorem { name: Some(n), body: None, .. } => {
                format!("{at}theorem {}", name(&n.text))
            }
            Unit::Theorem { name: Some(n), body: Some(body), .. } => {
                format!("{at}theorem {} = {}", name(&n.text), self.expr(body, 0, true, indent))
            }
            Unit::Module(module) => {
                let inner = Printer::for_module(module);
                let mut out = format!("{at}module {} {{\n", name(&module.name.text));
                if !module.extends.is_empty() {
                    out.push_str(&format!(
                        "{}extends {}\n",
                        pad(indent + 1),
                        names(&module.extends)
                    ));
                }
                for unit in &module.units {
                    out.push('\n');
                    out.push_str(&inner.unit(unit, indent + 1));
                    out.push('\n');
                }
                out.push_str(&format!("{at}}}"));
                out
            }
            Unit::Model(model) => print_model(&model.name.text, &model.config, indent),
        }
    }

    fn decls(&self, decls: &[OpDecl], indent: usize) -> String {
        decls.iter().map(|d| self.decl(d, indent)).collect::<Vec<_>>().join(", ")
    }

    fn decl(&self, decl: &OpDecl, indent: usize) -> String {
        let text = &decl.name.text;
        if OPERATOR_SYMBOLS.contains(&text.as_str()) {
            return format!("`{text}`");
        }
        let mut out = name(text);
        if decl.arity > 0 {
            out.push_str(&format!("({})", vec!["_"; decl.arity].join(", ")));
        }
        if let Some(ty) = &decl.ty {
            out.push_str(&format!(": {}", self.ty(ty, 0, true, indent)));
        }
        out
    }

    fn op_name(&self, text: &str) -> String {
        if OPERATOR_SYMBOLS.contains(&text) { format!("`{text}`") } else { name(text) }
    }

    /// A definition. At the top of a module it starts with its keyword; in a `let` it doesn't.
    fn definition(&self, def: &Definition, indent: usize, top: bool) -> String {
        if top && let DefinitionKind::Operator { body, .. } = &def.kind {
            self.initial.set(!mentions_primes(body));
        }
        let local = if def.local { "local " } else { "" };
        match &def.kind {
            DefinitionKind::Instance { params, instance } => {
                format!("{local}{}", self.instance(instance, Some((&def.name, params)), indent))
            }
            DefinitionKind::Function { bounds, body } => {
                let keyword = if top { "def " } else { "" };
                let head = format!(
                    "{local}{keyword}{}[{}]",
                    name(&def.name.text),
                    self.bounds(bounds, indent)
                );
                format!("{head}{}", self.body(body, indent, false))
            }
            DefinitionKind::Operator { params, body } => {
                let text = def.name.text.as_str();
                let no_params = params.is_empty();
                let keyword = if !top {
                    ""
                } else if no_params && text == "Init" {
                    return format!("{local}init{}", self.body(body, indent, false));
                } else if no_params && text == "Next" {
                    return format!("{local}next{}", self.body(body, indent, false));
                } else if no_params && self.inits.contains(text) {
                    "init "
                } else if no_params && self.nexts.contains(text) {
                    "next "
                } else if no_params && self.invariants.contains(text) {
                    "invariant "
                } else if no_params && self.properties.contains(text) {
                    "property "
                } else if no_params && reads_as_type(body) {
                    "type "
                } else if mentions_primes(body) {
                    "action "
                } else {
                    "def "
                };
                let mut head = format!("{local}{keyword}{}", self.op_name(text));
                if !no_params {
                    head.push_str(&format!("({})", self.decls(params, indent)));
                }
                format!("{head}{}", self.body(body, indent, keyword == "type "))
            }
        }
    }

    /// ` = e`, or ` { ... }` for a conjunction.
    fn body(&self, body: &Expr, indent: usize, is_type: bool) -> String {
        if is_type {
            return format!(" = {}", self.ty(body, 0, true, indent));
        }
        match &body.kind {
            ExprKind::And(items) => format!(" {}", self.block(items, indent, true)),
            _ => format!(" = {}", self.expr(body, 0, true, indent)),
        }
    }

    fn instance(
        &self,
        instance: &Instance,
        named: Option<(&Name, &Vec<OpDecl>)>,
        indent: usize,
    ) -> String {
        let local = if instance.local && named.is_none() { "local " } else { "" };
        let mut out = format!("{local}instance ");
        if let Some((n, params)) = named {
            out.push_str(&name(&n.text));
            if !params.is_empty() {
                out.push_str(&format!("({})", self.decls(params, indent)));
            }
            out.push_str(" = ");
        }
        out.push_str(&name(&instance.module.text));
        if !instance.substitutions.is_empty() {
            let subs: Vec<String> = instance
                .substitutions
                .iter()
                .map(|(n, e)| {
                    format!("{} = {}", self.op_name(&n.text), self.expr(e, 0, true, indent))
                })
                .collect();
            out.push_str(&format!("({})", subs.join(", ")));
        }
        out
    }

    // ---- blocks ----

    /// `{ a, b }` on one line when it is short, one item per line otherwise. `lines` prefers
    /// lines, as for a definition's body.
    fn block(&self, items: &[Expr], indent: usize, lines: bool) -> String {
        let printed: Vec<String> = items.iter().map(|item| self.item(item, indent + 1)).collect();
        let total: usize = printed.iter().map(String::len).sum();
        let one_line = !printed.iter().any(|p| p.contains('\n'))
            && total + 2 * printed.len() <= 60
            && (!lines || printed.len() == 1);
        if one_line {
            return format!("{{ {} }}", printed.join(", "));
        }
        let mut out = String::from("{\n");
        for item in printed {
            out.push_str(&pad(indent + 1));
            out.push_str(&item);
            out.push('\n');
        }
        out.push_str(&pad(indent));
        out.push('}');
        out
    }

    /// A conjunct of a block: `x' = e` assigns.
    fn item(&self, item: &Expr, indent: usize) -> String {
        if let ExprKind::Op("=", args) = &item.kind {
            let assigns = match &args[0].kind {
                ExprKind::Prime(_) => true,
                ExprKind::Name(n, a) => {
                    a.is_empty() && self.initial.get() && self.vars.contains(&n.text)
                }
                _ => false,
            };
            if assigns {
                let lhs = self.expr(&args[0], 11, false, indent);
                let rhs = self.expr(&args[1], 11, true, indent);
                return format!("{lhs} = {rhs}");
            }
        }
        self.expr(item, 0, true, indent)
    }

    /// Whether a conjunction or disjunction prints as `a and b` rather than a block.
    fn inline_junction(items: &[Expr]) -> bool {
        items.len() >= 2 && items.iter().map(size).sum::<usize>() <= 12
    }

    // ---- expressions ----

    fn prec(&self, expr: &Expr) -> Prec {
        match &expr.kind {
            ExprKind::Op(op, args) if args.len() == 2 => Prec::Level(binary(op).1),
            ExprKind::Op("SUBSET", _) => ATOM,
            ExprKind::Op(op, _) if is_postfix(op) => Prec::Level(POSTFIX),
            ExprKind::Op(op, _) => Prec::Level(prefix(op).map_or(100, |(_, level)| level - 1)),
            ExprKind::And(items) if Self::inline_junction(items) => Prec::Level(8),
            ExprKind::Or(items) if Self::inline_junction(items) => Prec::Level(6),
            ExprKind::Times(_) => Prec::Level(20),
            ExprKind::FnSet(..) => Prec::Level(11),
            ExprKind::Prime(_) | ExprKind::FnApply(..) | ExprKind::Field(..) => {
                Prec::Level(POSTFIX)
            }
            ExprKind::Except(_, updates) if updates.len() > 1 => Prec::Level(POSTFIX),
            ExprKind::Except(..) => Prec::Open,
            ExprKind::Forall(_, body) | ExprKind::Exists(_, body)
                if matches!(body.kind, ExprKind::And(_)) =>
            {
                ATOM
            }
            ExprKind::Forall(..)
            | ExprKind::Exists(..)
            | ExprKind::Choose(..)
            | ExprKind::If(..)
            | ExprKind::Let(..)
            | ExprKind::Lambda(..)
            | ExprKind::Label(..)
            | ExprKind::TemporalQuantifier { .. } => Prec::Open,
            ExprKind::Unchanged(_)
            | ExprKind::Enabled(_)
            | ExprKind::Always(_)
            | ExprKind::Eventually(_) => Prec::Level(TEMPORAL_OPERAND - 1),
            _ => ATOM,
        }
    }

    /// `expr`, in parentheses if a form binding at `bp` can't hold it bare. `tail` says nothing
    /// follows it, so a form open on the right may stay bare.
    fn expr(&self, expr: &Expr, bp: u8, tail: bool, indent: usize) -> String {
        let parens = match self.prec(expr) {
            Prec::Open => !tail,
            Prec::Level(level) => level < bp,
        };
        if parens {
            format!("({})", self.bare(expr, true, indent))
        } else {
            self.bare(expr, tail, indent)
        }
    }

    /// An element of a set, which may not start like a function's keys: `S -> T` takes
    /// parentheses.
    fn element(&self, expr: &Expr, tail: bool, indent: usize) -> String {
        if matches!(expr.kind, ExprKind::FnSet(..)) {
            format!("({})", self.bare(expr, true, indent))
        } else {
            self.expr(expr, 0, tail, indent)
        }
    }

    /// The operand of a prefix operator. Another prefix operator there needs no parentheses:
    /// `always eventually P`.
    fn operand(&self, expr: &Expr, bp: u8, tail: bool, indent: usize) -> String {
        let prefixed = match &expr.kind {
            ExprKind::Op(op, args) => args.len() == 1 && prefix(op).is_some(),
            ExprKind::Unchanged(_)
            | ExprKind::Enabled(_)
            | ExprKind::Always(_)
            | ExprKind::Eventually(_) => true,
            _ => false,
        };
        if prefixed { self.bare(expr, tail, indent) } else { self.expr(expr, bp, tail, indent) }
    }

    fn list(&self, items: &[Expr], indent: usize) -> String {
        items.iter().map(|e| self.expr(e, 0, true, indent)).collect::<Vec<_>>().join(", ")
    }

    fn binary(&self, op: &str, args: &[Expr], tail: bool, indent: usize, ty: bool) -> String {
        let (spelling, level, assoc) = binary(op);
        let spaced = spelling != "..";
        let (left, right) = match assoc {
            Assoc::Left => (level, level + 1),
            Assoc::Right => (level + 1, level),
            Assoc::None => (level + 1, level + 1),
        };
        let print = |e: &Expr, bp: u8, tail: bool| {
            if ty { self.ty(e, bp, tail, indent) } else { self.expr(e, bp, tail, indent) }
        };
        let (lhs, rhs) = (print(&args[0], left, false), print(&args[1], right, tail));
        if spaced { format!("{lhs} {spelling} {rhs}") } else { format!("{lhs}{spelling}{rhs}") }
    }

    fn chain(
        &self,
        items: &[Expr],
        word: &str,
        level: u8,
        tail: bool,
        indent: usize,
        ty: bool,
    ) -> String {
        let last = items.len() - 1;
        items
            .iter()
            .enumerate()
            .map(|(i, item)| {
                let tail = tail && i == last;
                if ty {
                    self.ty(item, level + 1, tail, indent)
                } else {
                    self.expr(item, level + 1, tail, indent)
                }
            })
            .collect::<Vec<_>>()
            .join(&format!(" {word} "))
    }

    fn bare(&self, expr: &Expr, tail: bool, indent: usize) -> String {
        match &expr.kind {
            ExprKind::Bool(b) => b.to_string(),
            ExprKind::Number(n) => n.to_string(),
            ExprKind::String(s) => string(s),
            ExprKind::Name(n, args) if args.is_empty() => self.op_name(&n.text),
            ExprKind::Name(n, args) => {
                format!("{}({})", self.op_name(&n.text), self.list(args, indent))
            }
            ExprKind::Qualified(steps) => steps
                .iter()
                .map(|step| match step {
                    Step::Name(n, args) if args.is_empty() => self.op_name(&n.text),
                    Step::Name(n, args) => {
                        format!("{}({})", self.op_name(&n.text), self.list(args, indent))
                    }
                    Step::Nth(n) => n.to_string(),
                    Step::Left => "<".into(),
                    Step::Right => ">".into(),
                    Step::Colon => ":".into(),
                    Step::At => "@".into(),
                    Step::Args(args) => format!("({})", self.list(args, indent)),
                })
                .collect::<Vec<_>>()
                .join("!"),
            ExprKind::Label(n, params, body) => {
                let params =
                    if params.is_empty() { String::new() } else { format!("({})", names(params)) };
                format!("{}{params}:: {}", name(&n.text), self.expr(body, 0, tail, indent))
            }
            ExprKind::Op(op, args) if args.len() == 2 => self.binary(op, args, tail, indent, false),
            ExprKind::Op("SUBSET", args) => {
                format!("Set[{}]", self.expr(&args[0], 0, true, indent))
            }
            ExprKind::Op(op, args) if is_postfix(op) => {
                format!("{} `{op}`", self.expr(&args[0], POSTFIX, false, indent))
            }
            ExprKind::Op(op, args) => {
                let (spelling, level) = prefix(op).unwrap_or(("?", 0));
                let operand = self.operand(&args[0], level, tail, indent);
                // `- -x`, not `--x`.
                let space = if spelling == "-" && operand.starts_with('-') { " " } else { "" };
                format!("{spelling}{space}{operand}")
            }
            ExprKind::And(items) if Self::inline_junction(items) => {
                self.chain(items, "and", 8, tail, indent, false)
            }
            ExprKind::Or(items) if Self::inline_junction(items) => {
                self.chain(items, "or", 6, tail, indent, false)
            }
            ExprKind::And(items) => format!("all {}", self.block(items, indent, false)),
            ExprKind::Or(items) => format!("any {}", self.block(items, indent, false)),
            ExprKind::Times(items) => self.chain(items, "times", 20, tail, indent, false),
            ExprKind::If(c, t, e) => format!(
                "if {} then {} else {}",
                self.expr(c, 0, true, indent),
                self.expr(t, 0, true, indent),
                self.expr(e, 0, tail, indent)
            ),
            ExprKind::Case(arms, other) => {
                let mut items: Vec<String> = arms
                    .iter()
                    .map(|(guard, value)| {
                        format!(
                            "{} => {}",
                            self.expr(guard, CASE_GUARD, false, indent + 1),
                            self.expr(value, 0, true, indent + 1)
                        )
                    })
                    .collect();
                if let Some(other) = other {
                    items.push(format!("other => {}", self.expr(other, 0, true, indent + 1)));
                }
                format!("case {}", Self::lines(items, indent))
            }
            ExprKind::Let(defs, body) => {
                let items: Vec<String> = defs
                    .iter()
                    .map(|item| match item {
                        LetItem::Definition(def) => self.definition(def, indent + 1, false),
                        LetItem::Recursive(decls) => {
                            format!("recursive {}", self.decls(decls, indent + 1))
                        }
                    })
                    .collect();
                // `recursive F(_), G(x) = e` would read as two declarations: a `recursive`
                // ends at its line.
                let lines = if defs.iter().any(|d| matches!(d, LetItem::Recursive(_))) {
                    Self::block_lines(items, indent)
                } else {
                    Self::lines(items, indent)
                };
                format!("let {lines} in {}", self.expr(body, 0, tail, indent))
            }
            ExprKind::Forall(bounds, body) | ExprKind::Exists(bounds, body) => {
                let word = if matches!(expr.kind, ExprKind::Forall(..)) { "all" } else { "any" };
                let bounds = self.bounds(bounds, indent);
                match &body.kind {
                    ExprKind::And(items) => {
                        format!("{word} {bounds} {}", self.block(items, indent, false))
                    }
                    _ => format!("{word} {bounds}: {}", self.expr(body, 0, tail, indent)),
                }
            }
            ExprKind::Choose(bound, body) => format!(
                "choose {}: {}",
                self.bounds(std::slice::from_ref(bound), indent),
                self.expr(body, 0, tail, indent)
            ),
            ExprKind::SetEnum(items) => {
                let items: Vec<String> =
                    items.iter().map(|e| self.element(e, true, indent)).collect();
                format!("{{{}}}", items.join(", "))
            }
            ExprKind::SetFilter(bound, pred) => format!(
                "{{{} in {} if {}}}",
                pattern(&bound.pattern),
                self.expr(
                    bound.set.as_ref().expect("a filter's bound has a set"),
                    11,
                    false,
                    indent
                ),
                self.expr(pred, 0, true, indent)
            ),
            ExprKind::SetMap(body, bounds) => format!(
                "{{{} for {}}}",
                self.element(body, false, indent),
                self.bounds(bounds, indent)
            ),
            ExprKind::FnCons(bounds, body) => {
                let keys: Vec<String> = bounds.iter().map(|b| pattern(&b.pattern)).collect();
                format!(
                    "{{{} -> {} for {}}}",
                    keys.join(", "),
                    self.element(body, false, indent),
                    self.bounds(bounds, indent)
                )
            }
            ExprKind::Tuple(items) => format!("[{}]", self.list(items, indent)),
            ExprKind::FnApply(f, args) => {
                format!("{}[{}]", self.expr(f, POSTFIX, false, indent), self.list(args, indent))
            }
            ExprKind::FnSet(domain, range) => format!(
                "{} -> {}",
                self.expr(domain, 12, false, indent),
                self.expr(range, 11, tail, indent)
            ),
            ExprKind::Record(fields) => {
                let fields: Vec<String> = fields
                    .iter()
                    .enumerate()
                    .map(|(i, (field, value))| match &value.kind {
                        ExprKind::Name(n, args)
                            if i > 0
                                && args.is_empty()
                                && n.text == field.text
                                && is_plain_name(&n.text) =>
                        {
                            n.text.clone()
                        }
                        _ => format!("{}: {}", field.text, self.expr(value, 0, true, indent)),
                    })
                    .collect();
                format!("{{{}}}", fields.join(", "))
            }
            ExprKind::RecordSet(fields) => {
                let fields: Vec<String> = fields
                    .iter()
                    .map(|(field, set)| {
                        format!("{}: {}", field.text, self.expr(set, 0, true, indent))
                    })
                    .collect();
                format!("[{}]", fields.join(", "))
            }
            ExprKind::Field(record, field) => {
                format!("{}.{}", self.expr(record, POSTFIX, false, indent), field.text)
            }
            ExprKind::Except(f, updates) => {
                let f = self.expr(f, POSTFIX, false, indent);
                if let [update] = &updates[..] {
                    return format!("{f} with {}", self.update(update, tail, indent));
                }
                let updates: Vec<String> =
                    updates.iter().map(|u| self.update(u, true, indent + 1)).collect();
                format!("{f} with {}", Self::lines(updates, indent))
            }
            ExprKind::At => "@".into(),
            ExprKind::Prime(e) => format!("{}'", self.expr(e, POSTFIX, false, indent)),
            ExprKind::Unchanged(e) => {
                format!("unchanged {}", self.operand(e, TEMPORAL_OPERAND, tail, indent))
            }
            ExprKind::Enabled(e) => {
                format!("enabled {}", self.operand(e, TEMPORAL_OPERAND, tail, indent))
            }
            ExprKind::Always(e) => {
                format!("always {}", self.operand(e, TEMPORAL_OPERAND, tail, indent))
            }
            ExprKind::Eventually(e) => {
                format!("eventually {}", self.operand(e, TEMPORAL_OPERAND, tail, indent))
            }
            ExprKind::BoxAction(action, vars) => {
                format!("[{}]_{}", self.expr(action, 0, true, indent), self.subscript(vars, indent))
            }
            ExprKind::AngleAction(action, vars) => {
                format!(
                    "<<{}>>_{}",
                    self.expr(action, 0, true, indent),
                    self.subscript(vars, indent)
                )
            }
            ExprKind::Fairness { strong, vars, action } => format!(
                "{}{}({})",
                if *strong { "SF_" } else { "WF_" },
                self.subscript(vars, indent),
                self.expr(action, 0, true, indent)
            ),
            ExprKind::Lambda(params, body) => {
                format!("lambda {}: {}", names(params), self.expr(body, 0, tail, indent))
            }
            ExprKind::TemporalQuantifier { forall, names: bound, body } => format!(
                "{} var {}: {}",
                if *forall { "all" } else { "any" },
                names(bound),
                self.expr(body, 0, tail, indent)
            ),
        }
    }

    /// A block of already printed items, one line if short.
    fn lines(items: Vec<String>, indent: usize) -> String {
        let total: usize = items.iter().map(String::len).sum();
        if !items.iter().any(|i| i.contains('\n')) && total + 2 * items.len() <= 60 {
            return format!("{{ {} }}", items.join(", "));
        }
        Self::block_lines(items, indent)
    }

    /// A block of already printed items, one per line.
    fn block_lines(items: Vec<String>, indent: usize) -> String {
        let mut out = String::from("{\n");
        for item in items {
            out.push_str(&pad(indent + 1));
            out.push_str(&item);
            out.push('\n');
        }
        out.push_str(&pad(indent));
        out.push('}');
        out
    }

    fn update(&self, update: &ExceptUpdate, tail: bool, indent: usize) -> String {
        let path: String = update
            .path
            .iter()
            .map(|key| match key {
                ExceptKey::Index(args) => format!("[{}]", self.list(args, indent)),
                ExceptKey::Field(field) => format!(".{}", field.text),
            })
            .collect();
        format!("{path} = {}", self.expr(&update.value, 0, tail, indent))
    }

    fn subscript(&self, vars: &Expr, indent: usize) -> String {
        match &vars.kind {
            ExprKind::Name(n, args) if args.is_empty() && !OPERATOR_SYMBOLS.contains(&n.text.as_str()) => {
                name(&n.text)
            }
            ExprKind::Qualified(steps)
                if steps.iter().all(|s| matches!(s, Step::Name(n, a) if a.is_empty() && !OPERATOR_SYMBOLS.contains(&n.text.as_str()))) =>
            {
                self.bare(vars, true, indent)
            }
            ExprKind::Tuple(_) => self.bare(vars, true, indent),
            _ => format!("({})", self.bare(vars, true, indent)),
        }
    }

    /// Bounds, with names before a shared set written once: `x, y in S`.
    fn bounds(&self, bounds: &[Bound], indent: usize) -> String {
        let mut out = Vec::new();
        let mut i = 0;
        while i < bounds.len() {
            let bound = &bounds[i];
            let Some(set) = &bound.set else {
                out.push(pattern(&bound.pattern));
                i += 1;
                continue;
            };
            let mut group = vec![pattern(&bound.pattern)];
            // Names that share this set's source, as `x, y \in S` makes them.
            if matches!(bound.pattern, Pattern::Name(_)) {
                while let Some(next) = bounds.get(i + 1)
                    && matches!(next.pattern, Pattern::Name(_))
                    && next.set.as_ref().is_some_and(|s| s.span == set.span && set.span.end > 0)
                {
                    group.push(pattern(&next.pattern));
                    i += 1;
                }
            }
            out.push(format!("{} in {}", group.join(", "), self.expr(set, 11, false, indent)));
            i += 1;
        }
        out.join(", ")
    }

    // ---- types ----

    /// `expr` read as a type: a singleton set of a literal is the literal, and a set of records
    /// is `{f: T}`.
    fn ty(&self, expr: &Expr, bp: u8, tail: bool, indent: usize) -> String {
        self.ty_at(expr, bp, tail, indent, true)
    }

    /// `expr` as a type. `bare` lets a singleton set of a literal print as the literal, which
    /// reads well as an alternative (`"a" | "b"`), a field or a range, and not under `\`.
    fn ty_at(&self, expr: &Expr, bp: u8, tail: bool, indent: usize, bare: bool) -> String {
        let parens = match self.prec(expr) {
            Prec::Open => !tail,
            Prec::Level(level) => level < bp,
        };
        let printed = match &expr.kind {
            ExprKind::SetEnum(items) if bare && items.len() == 1 && is_literal(&items[0]) => {
                return self.bare(&items[0], true, indent);
            }
            ExprKind::RecordSet(fields) => {
                let fields: Vec<String> = fields
                    .iter()
                    .map(|(field, ty)| format!("{}: {}", field.text, self.ty(ty, 0, true, indent)))
                    .collect();
                return format!("{{{}}}", fields.join(", "));
            }
            ExprKind::Op("SUBSET", args) => {
                return format!("Set[{}]", self.ty(&args[0], 0, true, indent));
            }
            ExprKind::Op("\\cup", _) if bp == 0 && tail => {
                // A long union takes a line for each alternative.
                let mut alternatives = Vec::new();
                let mut left = expr;
                while let ExprKind::Op("\\cup", args) = &left.kind {
                    alternatives.push(&args[1]);
                    left = &args[0];
                }
                alternatives.push(left);
                alternatives.reverse();
                let printed: Vec<String> = alternatives
                    .iter()
                    .enumerate()
                    .map(|(i, alt)| self.ty(alt, if i == 0 { 16 } else { 17 }, false, indent + 1))
                    .collect();
                let total: usize = printed.iter().map(String::len).sum();
                if total + 3 * printed.len() <= 80 || printed.iter().any(|p| p.contains('\n')) {
                    self.binary("\\cup", self.cup_args(expr), true, indent, true)
                } else {
                    printed.join(&format!("\n{}| ", pad(indent + 1)))
                }
            }
            ExprKind::Op(op @ ("\\cup" | "\\cap" | "\\"), args) => {
                let (spelling, level, assoc) = binary(op);
                let (left, right) = match assoc {
                    Assoc::Left => (level, level + 1),
                    _ => (level + 1, level + 1),
                };
                let bare = *op == "\\cup";
                let lhs = self.ty_at(&args[0], left, false, indent, bare);
                let rhs = self.ty_at(&args[1], right, tail || parens, indent, bare);
                format!("{lhs} {spelling} {rhs}")
            }
            ExprKind::FnSet(domain, range) => format!(
                "{} -> {}",
                self.ty(domain, 12, false, indent),
                self.ty(range, 11, tail || parens, indent)
            ),
            ExprKind::Times(items) => self.chain(items, "times", 20, tail || parens, indent, true),
            _ => return self.expr(expr, bp, tail, indent),
        };
        if parens { format!("({printed})") } else { printed }
    }

    fn cup_args<'e>(&self, expr: &'e Expr) -> &'e [Expr] {
        match &expr.kind {
            ExprKind::Op(_, args) => args,
            _ => std::slice::from_ref(expr),
        }
    }
}

fn pattern(pattern: &Pattern) -> String {
    match pattern {
        Pattern::Name(n) => name(&n.text),
        Pattern::Tuple(list) => format!("[{}]", names(list)),
    }
}

fn value(cfg: &CfgValue) -> String {
    match cfg {
        CfgValue::Number(n) => n.to_string(),
        CfgValue::String(s) => string(s),
        CfgValue::Bool(b) => b.to_string(),
        CfgValue::ModelValue(v) => {
            if v.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                format!(":{v}")
            } else {
                format!(":`{v}`")
            }
        }
        CfgValue::Set(items) => {
            format!("{{{}}}", items.iter().map(value).collect::<Vec<_>>().join(", "))
        }
    }
}

/// Prints a model: what a TLC config says, as a `.spock` model named `name`.
pub fn print_model(model: &str, config: &Config, indent: usize) -> String {
    let at = pad(indent);
    let inner = pad(indent + 1);
    let mut items = Vec::new();
    for binding in &config.constants {
        let mut lhs: Vec<String> = binding.instances.iter().map(|n| name(&n.text)).collect();
        lhs.push(name(&binding.name.text));
        let mut line = lhs.join("!");
        let rhs = match &binding.rhs {
            ConstantRhs::Value { args, value: v } => {
                if !args.is_empty() {
                    line.push_str(&format!(
                        "({})",
                        args.iter().map(value).collect::<Vec<_>>().join(", ")
                    ));
                }
                value(v)
            }
            ConstantRhs::Substitution(with) => name(&with.text),
        };
        line.push_str(&format!(" = {rhs}"));
        if let Some(module) = &binding.module {
            line.push_str(&format!(" in {}", name(&module.text)));
        }
        items.push(line);
    }
    let default_behavior = config.specification.is_none()
        && config.init.as_ref().is_some_and(|n| n.text == "Init")
        && config.next.as_ref().is_some_and(|n| n.text == "Next");
    if !default_behavior {
        // Without `no behavior`, a model with no `spec` gets `Init` and `Next` for what it
        // leaves out.
        if config.specification.is_none() && (config.init.is_none() || config.next.is_none()) {
            items.push("no behavior".into());
        }
        if let Some(init) = &config.init {
            items.push(format!("init {}", name(&init.text)));
        }
        if let Some(next) = &config.next {
            items.push(format!("next {}", name(&next.text)));
        }
        if let Some(spec) = &config.specification {
            items.push(format!("spec {}", name(&spec.text)));
        }
    }
    let mut list = |word: &str, names: &[Name]| {
        if !names.is_empty() {
            items.push(format!("{word} {}", model_names(names)));
        }
    };
    list("check", &config.invariants);
    list("property", &config.properties);
    list("constraint", &config.constraints);
    list("action_constraint", &config.action_constraints);
    list("symmetry", config.symmetry.as_slice());
    list("view", config.view.as_slice());
    list("alias", config.alias.as_slice());
    list("postcondition", &config.postconditions);
    match config.check_deadlock {
        Some(true) => items.push("check deadlock".into()),
        Some(false) => items.push("allow deadlock".into()),
        None => {}
    }
    for (section, names) in &config.experimental {
        items.push(format!("experimental {} {}", name(&section.text), model_names(names)));
    }
    let mut out = format!("{at}model {} {{\n", name(model));
    for item in items {
        out.push_str(&format!("{inner}{item}\n"));
    }
    out.push_str(&format!("{at}}}"));
    out
}
