//! The syntax of a module, as written in TLA+ or in `.spock`: names are not resolved yet.
//!
//! Both syntaxes parse to this tree (RFD0003). What only `.spock` can say, declared types and
//! models, is empty in a tree parsed from TLA+.

use crate::{cfg::Config, span::Span};

/// A name and where it was written.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Name {
    pub text: String,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Module {
    pub name: Name,
    pub extends: Vec<Name>,
    pub units: Vec<Unit>,
    pub span: Span,
}

/// A top-level part of a module.
#[derive(Debug, Clone)]
pub enum Unit {
    Constants(Vec<OpDecl>),
    Variables(Vec<VarDecl>),
    /// `RECURSIVE Op(_)`: operators defined later that may call themselves.
    Recursive(Vec<OpDecl>),
    Definition(Definition),
    /// An unnamed `INSTANCE`, which brings the instantiated module's definitions into scope.
    Instance(Instance),
    Assume {
        name: Option<Name>,
        body: Expr,
    },
    /// A theorem. Its proof is skipped. A named theorem's statement is kept when it is an
    /// expression: `THEOREM T == e` lets `T` stand for `e`, as in `ASSUME T`.
    Theorem {
        name: Option<Name>,
        body: Option<Expr>,
        span: Span,
    },
    /// A module nested in this one. Spock doesn't use nested modules yet.
    Module(Module),
    /// A `.spock` model: what a `.cfg` says, with a name.
    Model(Box<ModelDecl>),
}

/// `model Name { ... }`, which replaces a TLC config.
#[derive(Debug, Clone)]
pub struct ModelDecl {
    pub name: Name,
    pub config: Config,
    pub span: Span,
}

/// A declared variable, and its type in `.spock`: `var x: T` checks `x \in T` on every state.
#[derive(Debug, Clone)]
pub struct VarDecl {
    pub name: Name,
    pub ty: Option<Expr>,
}

/// A declared operator: a constant or a parameter. `arity` is 0 for a plain name. An operator
/// declared by its symbol (`_ + _`, `-. _`, `_ ^+`) has the symbol as its name. `.spock` may
/// give a plain name a type, which isn't checked yet (RFD0003).
#[derive(Debug, Clone)]
pub struct OpDecl {
    pub name: Name,
    pub arity: usize,
    pub ty: Option<Expr>,
}

impl OpDecl {
    pub fn new(name: Name, arity: usize) -> Self {
        Self { name, arity, ty: None }
    }
}

#[derive(Debug, Clone)]
pub struct Definition {
    pub local: bool,
    pub name: Name,
    pub kind: DefinitionKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum DefinitionKind {
    /// `Op(p1, p2) == body`. An operator defined by its symbol (`a \prec b == body`,
    /// `-. a == body`, `L^+ == body`) has the symbol as its name.
    Operator { params: Vec<OpDecl>, body: Expr },
    /// `f[x \in S] == body`, which may refer to `f`.
    Function { bounds: Vec<Bound>, body: Expr },
    /// `M(p) == INSTANCE Module WITH ...`.
    Instance { params: Vec<OpDecl>, instance: Instance },
}

#[derive(Debug, Clone)]
pub struct Instance {
    pub local: bool,
    pub module: Name,
    pub substitutions: Vec<(Name, Expr)>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

impl Expr {
    pub fn new(kind: ExprKind, span: Span) -> Self {
        Self { kind, span }
    }
}

/// What a bound variable is bound to: `x \in S`, `<<x, y>> \in S`, or `x` with no set.
#[derive(Debug, Clone)]
pub struct Bound {
    pub pattern: Pattern,
    pub set: Option<Expr>,
}

#[derive(Debug, Clone)]
pub enum Pattern {
    Name(Name),
    Tuple(Vec<Name>),
}

impl Pattern {
    pub fn names(&self) -> &[Name] {
        match self {
            Pattern::Name(name) => std::slice::from_ref(name),
            Pattern::Tuple(names) => names,
        }
    }
}

/// One `![a].b = e` update of an `EXCEPT`.
#[derive(Debug, Clone)]
pub struct ExceptUpdate {
    pub path: Vec<ExceptKey>,
    pub value: Expr,
}

#[derive(Debug, Clone)]
pub enum ExceptKey {
    /// `![a]`, or `![a, b]` for a function of several arguments.
    Index(Vec<Expr>),
    /// `!.field`.
    Field(Name),
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    Bool(bool),
    Number(i64),
    String(String),
    /// A name: a variable, constant, bound variable or operator, possibly applied to arguments.
    /// An operator passed by its symbol, as `+` in `F(+, 0)`, is a name too.
    Name(Name, Vec<Expr>),
    /// `M!Op(args)`, `M(x)!Op`, `Init!1` or `A!:`: a name, then the steps that select from it.
    Qualified(Vec<Step>),
    /// `lab :: e` or `lab(x, y) :: e`: a label, which names `e` but doesn't change its meaning.
    Label(Name, Vec<Name>, Box<Expr>),
    /// A prefix, infix or postfix operator, by its canonical spelling. Unary minus is `-.`.
    /// User-defined operators spelled with symbols, such as `\prec`, are `Op` too.
    Op(&'static str, Vec<Expr>),
    And(Vec<Expr>),
    Or(Vec<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Case(Vec<(Expr, Expr)>, Option<Box<Expr>>),
    Let(Vec<LetItem>, Box<Expr>),
    Forall(Vec<Bound>, Box<Expr>),
    Exists(Vec<Bound>, Box<Expr>),
    Choose(Box<Bound>, Box<Expr>),
    SetEnum(Vec<Expr>),
    /// `{x \in S : P}`
    SetFilter(Box<Bound>, Box<Expr>),
    /// `{e : x \in S, y \in T}`
    SetMap(Box<Expr>, Vec<Bound>),
    Tuple(Vec<Expr>),
    /// `[x \in S |-> e]`
    FnCons(Vec<Bound>, Box<Expr>),
    /// `f[a]`, or `f[a, b]` for a function of several arguments.
    FnApply(Box<Expr>, Vec<Expr>),
    /// `[S -> T]`
    FnSet(Box<Expr>, Box<Expr>),
    /// `[a |-> e, b |-> f]`
    Record(Vec<(Name, Expr)>),
    /// `[a : S, b : T]`
    RecordSet(Vec<(Name, Expr)>),
    /// `r.field`
    Field(Box<Expr>, Name),
    Except(Box<Expr>, Vec<ExceptUpdate>),
    /// `@` in an `EXCEPT` update: the value being replaced.
    At,
    /// `A \X B \X C`
    Times(Vec<Expr>),
    Prime(Box<Expr>),
    Unchanged(Box<Expr>),
    Enabled(Box<Expr>),
    /// `[A]_v`
    BoxAction(Box<Expr>, Box<Expr>),
    /// `<<A>>_v`
    AngleAction(Box<Expr>, Box<Expr>),
    Always(Box<Expr>),
    Eventually(Box<Expr>),
    /// `WF_v(A)` and `SF_v(A)`.
    Fairness {
        strong: bool,
        vars: Box<Expr>,
        action: Box<Expr>,
    },
    Lambda(Vec<Name>, Box<Expr>),
    /// `\AA x : F` and `\EE x : F`, temporal quantifiers.
    TemporalQuantifier {
        forall: bool,
        names: Vec<Name>,
        body: Box<Expr>,
    },
}

/// One step of a [`ExprKind::Qualified`] path.
#[derive(Debug, Clone)]
pub enum Step {
    /// `Op` or `Op(args)`: a definition, of an instance when it follows another step.
    Name(Name, Vec<Expr>),
    /// `!n`: the n-th conjunct, disjunct or operand, from 1.
    Nth(i64),
    /// `!<`: the left operand.
    Left,
    /// `!>`: the right operand.
    Right,
    /// `!:`: the statement of a named assumption or theorem, or the body of a binder.
    Colon,
    /// `!@`: the body of a binder, its bound variables left free.
    At,
    /// `!(e1, e2)`: the body of a binder, its bound variables replaced by the arguments.
    Args(Vec<Expr>),
}

/// A definition in a `LET`, or a `RECURSIVE` declaration there.
#[derive(Debug, Clone)]
pub enum LetItem {
    Definition(Definition),
    Recursive(Vec<OpDecl>),
}

impl Expr {
    /// Calls `f` on this expression and every expression in it, the bodies of `LET`
    /// definitions included.
    pub fn walk(&self, f: &mut dyn FnMut(&Expr)) {
        walk(self, f);
    }
}

impl Definition {
    /// Calls `f` on every expression of the definition.
    pub fn walk(&self, f: &mut dyn FnMut(&Expr)) {
        match &self.kind {
            DefinitionKind::Operator { params, body } => {
                for param in params {
                    if let Some(ty) = &param.ty {
                        walk(ty, f);
                    }
                }
                walk(body, f);
            }
            DefinitionKind::Function { bounds, body } => {
                for bound in bounds {
                    if let Some(set) = &bound.set {
                        walk(set, f);
                    }
                }
                walk(body, f);
            }
            DefinitionKind::Instance { instance, .. } => {
                for (_, value) in &instance.substitutions {
                    walk(value, f);
                }
            }
        }
    }
}

fn walk(expr: &Expr, f: &mut dyn FnMut(&Expr)) {
    f(expr);
    let each = |items: &[Expr], f: &mut dyn FnMut(&Expr)| {
        for item in items {
            walk(item, f);
        }
    };
    let bounds = |bounds: &[Bound], f: &mut dyn FnMut(&Expr)| {
        for bound in bounds {
            if let Some(set) = &bound.set {
                walk(set, f);
            }
        }
    };
    match &expr.kind {
        ExprKind::Name(_, args) => each(args, f),
        ExprKind::Qualified(steps) => {
            for step in steps {
                match step {
                    Step::Name(_, args) | Step::Args(args) => each(args, f),
                    _ => {}
                }
            }
        }
        ExprKind::Label(_, _, e)
        | ExprKind::Prime(e)
        | ExprKind::Unchanged(e)
        | ExprKind::Enabled(e)
        | ExprKind::Always(e)
        | ExprKind::Eventually(e)
        | ExprKind::Lambda(_, e)
        | ExprKind::TemporalQuantifier { body: e, .. }
        | ExprKind::Field(e, _) => walk(e, f),
        ExprKind::Op(_, args)
        | ExprKind::And(args)
        | ExprKind::Or(args)
        | ExprKind::SetEnum(args)
        | ExprKind::Tuple(args)
        | ExprKind::Times(args) => each(args, f),
        ExprKind::If(a, b, c) => {
            walk(a, f);
            walk(b, f);
            walk(c, f);
        }
        ExprKind::Case(arms, other) => {
            for (guard, value) in arms {
                walk(guard, f);
                walk(value, f);
            }
            if let Some(other) = other {
                walk(other, f);
            }
        }
        ExprKind::Let(items, body) => {
            for item in items {
                if let LetItem::Definition(def) = item {
                    def.walk(f);
                }
            }
            walk(body, f);
        }
        ExprKind::Forall(b, body) | ExprKind::Exists(b, body) | ExprKind::FnCons(b, body) => {
            bounds(b, f);
            walk(body, f);
        }
        ExprKind::SetMap(body, b) => {
            walk(body, f);
            bounds(b, f);
        }
        ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
            bounds(std::slice::from_ref(b), f);
            walk(body, f);
        }
        ExprKind::FnApply(g, args) => {
            walk(g, f);
            each(args, f);
        }
        ExprKind::FnSet(a, b)
        | ExprKind::BoxAction(a, b)
        | ExprKind::AngleAction(a, b)
        | ExprKind::Fairness { vars: a, action: b, .. } => {
            walk(a, f);
            walk(b, f);
        }
        ExprKind::Record(fields) | ExprKind::RecordSet(fields) => {
            for (_, value) in fields {
                walk(value, f);
            }
        }
        ExprKind::Except(g, updates) => {
            walk(g, f);
            for update in updates {
                for key in &update.path {
                    if let ExceptKey::Index(args) = key {
                        each(args, f);
                    }
                }
                walk(&update.value, f);
            }
        }
        ExprKind::Bool(_) | ExprKind::Number(_) | ExprKind::String(_) | ExprKind::At => {}
    }
}
