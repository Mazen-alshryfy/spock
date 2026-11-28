//! The syntax of a TLA+ module, as written: names are not resolved yet.

use crate::span::Span;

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
    Variables(Vec<Name>),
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
}

/// A declared operator: a constant or a parameter. `arity` is 0 for a plain name. An operator
/// declared by its symbol (`_ + _`, `-. _`, `_ ^+`) has the symbol as its name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpDecl {
    pub name: Name,
    pub arity: usize,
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
