//! The safety parts of temporal properties, which the search checks as TLC does (RFD0004,
//! Temporal properties).
//!
//! A property is split into parts at `&&` and at `all`, whose domains are constant, as TLC's
//! `SpecProcessor.processConfigProps` splits a `PROPERTY`. Then:
//! - a part about the first state alone, with no `always`, `eventually` or `leads_to` and no
//!   step, is checked on every initial state after the invariants: TLC's implied inits;
//! - `always(p)` of a state formula `p` is an invariant;
//! - `always(p)` of a step formula `p` is a step property, checked on every step that changes
//!   the state: TLA+'s `[][p]_state`;
//! - any other part is liveness, which the engine doesn't check yet. Its property is reported
//!   unchecked; its other parts are still checked.
//!
//! Each checked part becomes a function of the program, `fn(self: State) -> Bool` or
//! `fn(self: State, next: State) -> Bool`, named after its property, so the compiler and the
//! search treat it as they treat the model's own predicates.

use std::borrow::Cow;

use spock_ir::{
    BinOp, Domain, Expr, ExprKind, FnId, Function, Local, LocalId, PathStep, Pattern, Program,
    Property, Span, Temporal, Ty, Type, UnOp,
};

/// A program whose model checks the safety parts of its properties.
pub(crate) struct Lowered<'p> {
    /// The program, its model's invariants and step properties extended with the parts.
    pub program: Cow<'p, Program>,
    /// The parts about the first state, checked on every initial state.
    pub initial: Vec<FnId>,
    /// The properties with a part the engine doesn't check.
    pub unchecked: Vec<String>,
}

/// Where a part of a property is checked.
enum Part<'t> {
    /// On every initial state.
    Initial(&'t Temporal),
    /// On every state.
    Invariant(&'t Temporal),
    /// On every step that changes the state.
    Step(&'t Temporal),
    Liveness,
}

/// What a formula reads, the most of its parts.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Level {
    State,
    Step,
    Temporal,
}

pub(crate) fn lower(program: &Program) -> Lowered<'_> {
    let properties = &program.model.properties;
    if properties.is_empty() {
        return Lowered { program: Cow::Borrowed(program), initial: Vec::new(), unchecked: vec![] };
    }
    let mut lowered = program.clone();
    let mut initial = Vec::new();
    let mut unchecked = Vec::new();
    for property in properties {
        let mut parts = Vec::new();
        conjuncts(&property.formula, &mut Vec::new(), &mut parts);
        let mut liveness = false;
        for (binders, formula) in parts {
            match part(formula) {
                Part::Initial(p) => initial.push(function(&mut lowered, property, &binders, p, 1)),
                Part::Invariant(p) => {
                    let f = function(&mut lowered, property, &binders, p, 1);
                    lowered.model.invariants.push(f);
                }
                Part::Step(p) => {
                    let f = function(&mut lowered, property, &binders, p, 2);
                    lowered.model.step_properties.push(f);
                }
                Part::Liveness => liveness = true,
            }
        }
        if liveness {
            unchecked.push(property.name.clone());
        }
    }
    Lowered { program: Cow::Owned(lowered), initial, unchecked }
}

/// The parts of `formula` that must all hold, each under the `all` binders around it.
fn conjuncts<'t>(
    formula: &'t Temporal,
    binders: &mut Vec<(LocalId, &'t Domain)>,
    parts: &mut Vec<(Vec<(LocalId, &'t Domain)>, &'t Temporal)>,
) {
    match formula {
        Temporal::And(formulas) => {
            formulas.iter().for_each(|formula| conjuncts(formula, binders, parts));
        }
        Temporal::All(local, domain, body) => {
            binders.push((*local, domain));
            conjuncts(body, binders, parts);
            binders.pop();
        }
        _ => parts.push((binders.clone(), formula)),
    }
}

fn part(formula: &Temporal) -> Part<'_> {
    match formula {
        Temporal::Always(p) if level(p) == Level::State => Part::Invariant(p),
        Temporal::Always(p) if level(p) == Level::Step => Part::Step(p),
        p if level(p) == Level::State => Part::Initial(p),
        _ => Part::Liveness,
    }
}

fn level(formula: &Temporal) -> Level {
    match formula {
        Temporal::State(..) => Level::State,
        Temporal::Step(..) => Level::Step,
        Temporal::Always(_) | Temporal::Eventually(_) | Temporal::LeadsTo(..) => Level::Temporal,
        Temporal::Not(p) | Temporal::All(_, _, p) | Temporal::Any(_, _, p) => level(p),
        Temporal::Implies(p, q) => level(p).max(level(q)),
        Temporal::And(ps) | Temporal::Or(ps) => ps.iter().map(level).max().unwrap_or(Level::State),
    }
}

/// Adds the predicate `fn(self: State[, next: State]) -> Bool` that `formula` is under
/// `binders`, and returns it. Its first `params` locals are the states, and the property's
/// locals follow.
fn function(
    program: &mut Program,
    property: &Property,
    binders: &[(LocalId, &Domain)],
    formula: &Temporal,
    params: u32,
) -> FnId {
    let span = property.span;
    let state = program.intern(Type::Def(program.state));
    let b = Build { by: params, bool: program.intern(Type::Bool), state, span };
    let names = ["self", "next"].into_iter().take(params as usize);
    let mut locals: Vec<Local> =
        names.map(|name| Local { name: name.to_owned(), ty: state, span }).collect();
    locals.extend(property.locals.iter().cloned());
    let mut body = b.formula(formula);
    if !binders.is_empty() {
        let binders = binders.iter().map(|(local, domain)| (b.local(*local), b.domain(domain)));
        let binders = binders.collect();
        body = b.bool(ExprKind::Quant { exists: false, binders, body: Box::new(body) });
    }
    let name = property.name.clone();
    let ret = b.bool;
    program.fns.push(Function { name, params, locals, ret, body, recursive: false, span });
    FnId(u32::try_from(program.fns.len() - 1).expect("fewer than 2^32 functions"))
}

/// Builds a predicate's body from a formula without temporal operators.
struct Build {
    /// How far the property's locals move: past the states.
    by: u32,
    bool: Ty,
    state: Ty,
    span: Span,
}

impl Build {
    fn bool(&self, kind: ExprKind) -> Expr {
        Expr { kind, ty: self.bool, span: self.span }
    }

    fn formula(&self, formula: &Temporal) -> Expr {
        let call = |f: FnId, states: u32, args: &[Expr]| {
            let states = (0..states).map(|i| Expr {
                kind: ExprKind::Local(LocalId(i)),
                ty: self.state,
                span: self.span,
            });
            let args = states.chain(args.iter().map(|arg| self.expr(arg))).collect();
            self.bool(ExprKind::Call(f, args))
        };
        let quant = |exists: bool, local: LocalId, domain: &Domain, body: &Temporal| {
            let binders = vec![(self.local(local), self.domain(domain))];
            self.bool(ExprKind::Quant { exists, binders, body: Box::new(self.formula(body)) })
        };
        let binary = |op, p, q| self.bool(ExprKind::Binary(op, Box::new(p), Box::new(q)));
        let fold = |op, formulas: &[Temporal], empty| {
            let mut parts = formulas.iter().map(|formula| self.formula(formula));
            let first = parts.next().unwrap_or_else(|| self.bool(ExprKind::Bool(empty)));
            parts.fold(first, |p, q| binary(op, p, q))
        };
        match formula {
            Temporal::State(f, args) => call(*f, 1, args),
            Temporal::Step(f, args) => call(*f, 2, args),
            Temporal::Not(p) => self.bool(ExprKind::Unary(UnOp::Not, Box::new(self.formula(p)))),
            Temporal::And(ps) => fold(BinOp::And, ps, true),
            Temporal::Or(ps) => fold(BinOp::Or, ps, false),
            Temporal::Implies(p, q) => binary(BinOp::Implies, self.formula(p), self.formula(q)),
            Temporal::All(local, domain, body) => quant(false, *local, domain, body),
            Temporal::Any(local, domain, body) => quant(true, *local, domain, body),
            Temporal::Always(_) | Temporal::Eventually(_) | Temporal::LeadsTo(..) => {
                unreachable!("a part checked as safety has no temporal operator inside")
            }
        }
    }

    fn local(&self, local: LocalId) -> LocalId {
        LocalId(local.0 + self.by)
    }

    fn expr(&self, expr: &Expr) -> Expr {
        let mut expr = expr.clone();
        shift(&mut expr, self.by);
        expr
    }

    fn domain(&self, domain: &Domain) -> Domain {
        let mut domain = domain.clone();
        shift_domain(&mut domain, self.by);
        domain
    }
}

/// Moves every local `expr` names, bound or used, `by` places.
fn shift(expr: &mut Expr, by: u32) {
    let local = |local: &mut LocalId| local.0 += by;
    let binders = |binders: &mut Vec<(LocalId, Domain)>| {
        for (l, domain) in binders {
            local(l);
            shift_domain(domain, by);
        }
    };
    match &mut expr.kind {
        ExprKind::Bool(_) | ExprKind::Int(_) | ExprKind::Atom(..) | ExprKind::Const(_) => {}
        ExprKind::Local(l) => local(l),
        ExprKind::Field(a, _) | ExprKind::Component(a, _) | ExprKind::Unary(_, a) => shift(a, by),
        ExprKind::Index(a, b) | ExprKind::Binary(_, a, b) => {
            shift(a, by);
            shift(b, by);
        }
        ExprKind::Builtin(_, args)
        | ExprKind::Call(_, args)
        | ExprKind::Struct(_, args)
        | ExprKind::Ctor(_, _, args)
        | ExprKind::Tuple(args)
        | ExprKind::Set(args)
        | ExprKind::Seq(args)
        | ExprKind::Enabled(_, args) => args.iter_mut().for_each(|arg| shift(arg, by)),
        ExprKind::If { cond, then, otherwise } => {
            shift(cond, by);
            shift(then, by);
            shift(otherwise, by);
        }
        ExprKind::Match { scrutinee, arms } => {
            shift(scrutinee, by);
            for (pattern, arm) in arms {
                shift_pattern(pattern, by);
                shift(arm, by);
            }
        }
        ExprKind::Let { local: l, value, body } => {
            local(l);
            shift(value, by);
            shift(body, by);
        }
        ExprKind::Map(pairs) => pairs.iter_mut().for_each(|(key, value)| {
            shift(key, by);
            shift(value, by);
        }),
        ExprKind::Update { base, updates } => {
            shift(base, by);
            for (path, value) in updates {
                for step in path {
                    if let PathStep::Index(key) = step {
                        shift(key, by);
                    }
                }
                shift(value, by);
            }
        }
        ExprKind::Quant { binders: bs, body, .. } => {
            binders(bs);
            shift(body, by);
        }
        ExprKind::SetOf { binders: bs, filter, value } => {
            binders(bs);
            if let Some(filter) = filter {
                shift(filter, by);
            }
            shift(value, by);
        }
        ExprKind::Choose { local: l, domain, body } => {
            local(l);
            shift_domain(domain, by);
            shift(body, by);
        }
        ExprKind::MapOf { local: l, domain, value } => {
            local(l);
            shift_domain(domain, by);
            shift(value, by);
        }
    }
}

fn shift_domain(domain: &mut Domain, by: u32) {
    match domain {
        Domain::Set(set) => shift(set, by),
        Domain::Type(_) => {}
    }
}

fn shift_pattern(pattern: &mut Pattern, by: u32) {
    match pattern {
        Pattern::Bind(local) => local.0 += by,
        Pattern::Ctor(_, _, patterns) | Pattern::Tuple(patterns) | Pattern::Or(patterns) => {
            patterns.iter_mut().for_each(|pattern| shift_pattern(pattern, by));
        }
        Pattern::Wild | Pattern::Bool(_) | Pattern::Int(_) | Pattern::Atom(..) => {}
    }
}
