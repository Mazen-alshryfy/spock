//! The syntax tree of a `.spock` file, as written: names are unresolved and nothing is typed.
//! `spock_types` resolves and checks it, and lowers it to `spock_ir`.

use crate::Span;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct File {
    pub items: Vec<Item>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ident {
    pub text: String,
    pub span: Span,
}

/// `a`, `State::init`, `Pc::Read`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Path {
    pub segments: Vec<Ident>,
    pub span: Span,
}

impl Path {
    pub fn last(&self) -> &Ident {
        self.segments.last().expect("a path has a segment")
    }

    /// The path as written: `Pc::Read`.
    pub fn text(&self) -> String {
        self.segments.iter().map(|s| s.text.as_str()).collect::<Vec<_>>().join("::")
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    Use(UseItem),
    Const(ConstItem),
    Type(TypeItem),
    Struct(StructItem),
    Impl(ImplItem),
    Fn(FnItem),
    Spec(SpecItem),
    Model(ModelItem),
}

impl Item {
    pub fn span(&self) -> Span {
        match self {
            Item::Use(i) => i.span,
            Item::Const(i) => i.span,
            Item::Type(i) => i.span,
            Item::Struct(i) => i.span,
            Item::Impl(i) => i.span,
            Item::Fn(i) => i.span,
            Item::Spec(i) => i.span,
            Item::Model(i) => i.span,
        }
    }
}

/// `use consensus { type Value = Value; }` or `use paxos as small { const N = 1; }`: the items
/// of another file of the same directory, named `consensus::X`, with the types and constants
/// it leaves to a model given in terms of this file's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UseItem {
    /// The file, without `.spock`.
    pub file: Ident,
    /// `as small`, if written.
    pub alias: Option<Ident>,
    pub givens: Vec<Given>,
    pub span: Span,
}

impl UseItem {
    /// The name the file's items are qualified with: the alias, or the file's name.
    pub fn name(&self) -> &Ident {
        self.alias.as_ref().unwrap_or(&self.file)
    }
}

/// What a `use` gives the used file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Given {
    /// `type Value = Value;`.
    Type { name: Ident, ty: TypeExpr, span: Span },
    /// `const N = N + 1;`.
    Const { name: Ident, value: Expr, span: Span },
}

/// `spec main { init = State::init; next = State::next; fairness = [..]; }`: behaviors that
/// a model can check, or refine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecItem {
    pub name: Ident,
    /// [`ModelEntry::Set`]s of `init`, `next` and `fairness`.
    pub entries: Vec<ModelEntry>,
    pub span: Span,
}

/// `const N: Int;` or `const LAST: Int = N - 1;`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstItem {
    pub name: Ident,
    pub ty: TypeExpr,
    pub value: Option<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeItem {
    pub name: Ident,
    pub def: TypeDef,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeDef {
    /// `type Proc;`: atoms the model gives.
    Atoms,
    /// `type Pc = | Read | Write { x: Int } | Done(Int)`.
    Variant(Vec<CtorDecl>),
    /// `type Node = 0..N;`.
    Alias(TypeExpr),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CtorDecl {
    pub name: Ident,
    pub payload: Payload,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Payload {
    None,
    /// `Some(Int)`.
    Positional(Vec<TypeExpr>),
    /// `Prepared { rm: RM }`.
    Named(Vec<FieldDecl>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructItem {
    pub name: Ident,
    pub fields: Vec<FieldDecl>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldDecl {
    pub name: Ident,
    pub ty: TypeExpr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImplItem {
    pub ty: Ident,
    pub items: Vec<FnItem>,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FnKind {
    Fn,
    Action,
}

/// `fn f(self, x: T) -> R { .. }` or `action a(self, x: T) -> State { .. }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnItem {
    pub kind: FnKind,
    pub name: Ident,
    /// Where `self` is written, if it is.
    pub self_param: Option<Span>,
    pub params: Vec<Param>,
    pub ret: TypeExpr,
    pub body: Block,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Param {
    pub name: Ident,
    pub ty: TypeExpr,
    pub span: Span,
}

/// `model name { .. }` or `model name { ..base; .. }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModelItem {
    pub name: Ident,
    pub base: Option<Ident>,
    pub entries: Vec<ModelEntry>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ModelEntry {
    /// `type Proc = {a, b};`.
    Atoms { ty: Ident, atoms: Vec<Ident>, span: Span },
    /// `const N = 3;`.
    Const { name: Ident, value: Expr, span: Span },
    /// `init = State::init;`, `invariants = [..];`, `deadlock = false;`.
    Set { key: Ident, value: Expr, span: Span },
    /// `spec = main;`: the spec's `init`, `next` and `fairness`.
    Spec { spec: Path, span: Span },
    /// `refines = [consensus::main via State::as_consensus];`.
    Refines { refinements: Vec<Refinement>, span: Span },
}

/// `consensus::main via State::as_consensus`: the model's behaviors, mapped by the function,
/// are behaviors of the spec.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refinement {
    pub spec: Path,
    pub map: Path,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeExpr {
    pub kind: TypeExprKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeExprKind {
    /// `Int`, `Proc`, `Set<T>`, `Map<K, V>`.
    Path(Path, Vec<TypeExpr>),
    /// `(A, B)`.
    Tuple(Vec<TypeExpr>),
    /// `lo..hi` or `lo..=hi`.
    Range { lo: Box<Expr>, hi: Box<Expr>, inclusive: bool },
}

/// `{ statements; tail }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail: Box<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stmt {
    /// `let pattern: T = value;`.
    Let { pattern: Pattern, ty: Option<TypeExpr>, value: Expr, span: Span },
    /// `require cond;`.
    Require { cond: Expr, span: Span },
    /// `require let pattern = value;`: a guard that `value` matches `pattern`, binding its
    /// names for the rest of the block.
    RequireLet { pattern: Pattern, value: Expr, span: Span },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExprKind {
    Bool(bool),
    Int(i64),
    /// A name: a local, a constant, a function, a constructor, `State::init`.
    Path(Path),
    SelfValue,
    /// `_`: a value a trace doesn't know (RFD0008). A spec has no use for it.
    Hole,
    /// `(a, b)`.
    Tuple(Vec<Expr>),
    /// `{a, b}`, `{}`.
    Set(Vec<Expr>),
    /// `{ value for binders if filter }`.
    SetOf {
        value: Box<Expr>,
        binders: Vec<Binder>,
        filter: Option<Box<Expr>>,
    },
    /// `{k -> v, ..}`.
    Map(Vec<(Expr, Expr)>),
    /// `{ key -> value for binders }`.
    MapOf {
        key: Box<Expr>,
        value: Box<Expr>,
        binders: Vec<Binder>,
    },
    /// `[a, b]`.
    Seq(Vec<Expr>),
    /// `S { f: e, g, ..base }`, a struct or a constructor with named fields. A field without a
    /// value is the local of the same name.
    Struct {
        path: Path,
        fields: Vec<(Ident, Option<Expr>)>,
        base: Option<Box<Expr>>,
    },
    /// `f(args)`, `Some(x)`, `weakly_fair(a, changes: v)`.
    Call {
        callee: Box<Expr>,
        args: Vec<Arg>,
    },
    /// `receiver.method(args)`.
    Method {
        receiver: Box<Expr>,
        method: Ident,
        args: Vec<Arg>,
    },
    Field {
        base: Box<Expr>,
        field: Ident,
    },
    /// `t.0`.
    Component {
        base: Box<Expr>,
        index: u32,
        index_span: Span,
    },
    Index {
        base: Box<Expr>,
        index: Box<Expr>,
    },
    Unary {
        op: UnaryOp,
        operand: Box<Expr>,
    },
    Binary {
        op: BinaryOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    /// `lo..hi`, `lo..=hi`.
    Range {
        lo: Box<Expr>,
        hi: Box<Expr>,
        inclusive: bool,
    },
    If {
        cond: Box<Expr>,
        then: Block,
        otherwise: Option<Box<Expr>>,
    },
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<Arm>,
    },
    Block(Block),
    /// `all binders { body }`, `any binders { body }`, `choose binder { body }`.
    Quant {
        quant: Quant,
        binders: Vec<Binder>,
        body: Block,
    },
    /// `any { a, b }`: every branch's successors.
    AnyOf(Vec<Expr>),
    /// `|s: State, t: State| body`.
    Closure {
        params: Vec<Param>,
        body: Box<Expr>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arg {
    pub name: Option<Ident>,
    pub value: Expr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Quant {
    All,
    Any,
    Choose,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binder {
    pub pattern: Pattern,
    pub domain: Domain,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Domain {
    /// `x in s`.
    In(Expr),
    /// `x: T`.
    Type(TypeExpr),
}

/// A change of a state in a trace, as `spock check` prints one: `pc[a] = Write` (RFD0008).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Change {
    pub path: Vec<PathStep>,
    pub value: Expr,
    pub span: Span,
}

/// A step of a path into a value: `procs[p].pc` is `[Field(procs), Index(p), Field(pc)]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PathStep {
    Field(Ident),
    Component(u32, Span),
    Index(Expr),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arm {
    pub pattern: Pattern,
    pub body: Expr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pattern {
    pub kind: PatternKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PatternKind {
    Wild,
    /// A name: a binding, or a constructor or atom without a payload. The checker decides.
    Path(Path),
    Int(i64),
    Bool(bool),
    /// `Some(p)`.
    Positional(Path, Vec<Pattern>),
    /// `Prepared { rm, bal: b, .. }`: a field without a pattern binds its name.
    Named {
        path: Path,
        fields: Vec<(Ident, Option<Pattern>)>,
        rest: bool,
    },
    Tuple(Vec<Pattern>),
    Or(Vec<Pattern>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Not,
    Neg,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryOp {
    Implies,
    Or,
    And,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    In,
    Union,
    Intersect,
    Add,
    Sub,
    Concat,
    Mul,
    Div,
    Rem,
}

impl BinaryOp {
    pub fn text(self) -> &'static str {
        match self {
            BinaryOp::Implies => "==>",
            BinaryOp::Or => "||",
            BinaryOp::And => "&&",
            BinaryOp::Eq => "==",
            BinaryOp::Ne => "!=",
            BinaryOp::Lt => "<",
            BinaryOp::Le => "<=",
            BinaryOp::Gt => ">",
            BinaryOp::Ge => ">=",
            BinaryOp::In => "in",
            BinaryOp::Union => "|",
            BinaryOp::Intersect => "&",
            BinaryOp::Add => "+",
            BinaryOp::Sub => "-",
            BinaryOp::Concat => "++",
            BinaryOp::Mul => "*",
            BinaryOp::Div => "/",
            BinaryOp::Rem => "%",
        }
    }
}
