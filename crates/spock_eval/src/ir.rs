//! The resolved program the interpreter runs: every name is a variable, a local, a module
//! operator or a built-in, so evaluation does no name lookups.
//!
//! A loaded program lives as long as the process (`Box::leak` in `Model::load`): evaluation
//! keeps `&'static` references into it in thunks and closures, and a check never unloads its
//! model.

use crate::value::{Str, Value};

pub type OpId = usize;

/// A bound variable, operator parameter or `LET` definition. Unique within a program.
pub type LocalId = u32;

#[derive(Debug, Clone)]
pub struct Program {
    pub vars: Vec<Str>,
    pub ops: Vec<OpDef>,
}

#[derive(Debug, Clone)]
pub struct OpDef {
    pub name: Str,
    pub params: Vec<Param>,
    pub body: Expr,
    pub kind: OpKind,
}

#[derive(Debug, Clone)]
pub enum OpKind {
    /// `Op(p) == body`.
    Operator,
    /// `f[x \in S] == body`: the operator's value is the function, and `body` may apply `f`.
    Function(FnSpec),
    /// Not loaded: nothing the model checks uses it.
    Unused,
}

#[derive(Debug, Clone, Copy)]
pub struct Param {
    pub id: LocalId,
    /// 0 for a value, `n` for an operator that takes `n` arguments.
    pub arity: usize,
}

#[derive(Debug, Clone)]
pub struct Binder {
    pub pattern: Pattern,
    /// `None` for an unbounded quantifier, which can't be enumerated.
    pub set: Option<Expr>,
}

#[derive(Debug, Clone)]
pub enum Pattern {
    Name(LocalId),
    /// `<<x, y>> \in S`
    Tuple(Vec<LocalId>),
}

/// A `LET` definition.
#[derive(Debug, Clone)]
pub struct LetDef {
    pub id: LocalId,
    pub name: Str,
    pub params: Vec<Param>,
    pub body: Expr,
    /// `Some` for `f[x \in S] == body`.
    pub function: Option<FnSpec>,
}

/// `f[x \in S] == body`: a function, given by its value at each argument.
#[derive(Debug, Clone)]
pub struct FnSpec {
    pub binders: Vec<Binder>,
    /// SANY's `RecursiveFcnSpec`: `body` applies `f`. TLC never builds such a function before
    /// it applies it (`Tool.evalAppl`, `OPCODE_rfs`).
    pub recursive: bool,
}

/// An operator passed as an argument.
#[derive(Debug, Clone)]
pub enum OpRef {
    /// A module operator, with the values of its leading instance parameters.
    User {
        op: OpId,
        leading: Vec<Expr>,
    },
    Builtin(Builtin),
    /// An operator parameter or `LET` operator in scope.
    Local(LocalId),
    /// `LAMBDA x, y : body`
    Lambda {
        params: Vec<Param>,
        body: Box<Expr>,
    },
}

#[derive(Debug, Clone)]
pub enum ExceptKey {
    Index(Expr),
    Field(Str),
}

#[derive(Debug, Clone)]
pub struct ExceptUpdate {
    pub path: Vec<ExceptKey>,
    pub value: Expr,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TemporalKind {
    Always,
    Eventually,
    WeakFairness,
    StrongFairness,
    LeadsTo,
    /// `-+->`
    WhilePlus,
    Quantifier,
}

#[derive(Debug, Clone)]
pub enum Expr {
    Value(Value),
    Var(usize),
    PrimedVar(usize),
    /// `e'` for an `e` that isn't a variable: `e` evaluated in the next state.
    Prime(Box<Expr>),
    Local(LocalId),
    /// An operator parameter or `LET` operator, applied.
    CallLocal(LocalId, Vec<Expr>),
    /// A module operator. Arguments for operator parameters are `OpArg`.
    Call(OpId, Vec<Expr>),
    /// `f[x]` for a function defined with `f[x \in S] == body`: evaluates `body`, so a
    /// recursive definition doesn't need the whole function first.
    ApplyFnDef(OpId, Vec<Expr>, Box<Expr>),
    Builtin(Builtin, Vec<Expr>),
    /// An operator as an argument. Evaluating it on its own is an error.
    OpArg(OpRef),
    And(Vec<Expr>),
    Or(Vec<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Case(Vec<(Expr, Expr)>, Option<Box<Expr>>),
    Let(Vec<LetDef>, Box<Expr>),
    Forall(Vec<Binder>, Box<Expr>),
    Exists(Vec<Binder>, Box<Expr>),
    Choose(Box<Binder>, Box<Expr>),
    SetEnum(Vec<Expr>),
    SetFilter(Box<Binder>, Box<Expr>),
    SetMap(Box<Expr>, Vec<Binder>),
    Tuple(Vec<Expr>),
    FnCons(Vec<Binder>, Box<Expr>),
    FnApply(Box<Expr>, Box<Expr>),
    FnSet(Box<Expr>, Box<Expr>),
    Record(Vec<(Str, Expr)>),
    RecordSet(Vec<(Str, Expr)>),
    Field(Box<Expr>, Str),
    /// `[f EXCEPT ...]`, with the local `@` is bound to in each update's value.
    Except(Box<Expr>, Vec<ExceptUpdate>, LocalId),
    Times(Vec<Expr>),
    Unchanged(Box<Expr>),
    Enabled(Box<Expr>),
    /// `[A]_v`
    BoxAction(Box<Expr>, Box<Expr>),
    /// `<<A>>_v`
    AngleAction(Box<Expr>, Box<Expr>),
    /// A temporal formula, which spock doesn't evaluate yet.
    Temporal(TemporalKind, Vec<Expr>),
}

/// The operators TLA+ and its standard modules define.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Builtin {
    // Logic.
    Not,
    Implies,
    Equiv,
    Eq,
    Neq,
    // Sets.
    In,
    NotIn,
    Subseteq,
    ProperSubset,
    Supseteq,
    ProperSupset,
    Cup,
    Cap,
    SetMinus,
    Powerset,
    BigUnion,
    Domain,
    Boolean,
    StringSet,
    // Naturals and Integers.
    Plus,
    Minus,
    Times,
    Exp,
    Div,
    Mod,
    Neg,
    Lt,
    Gt,
    Le,
    Ge,
    Range,
    Nat,
    Int,
    // Sequences.
    Seq,
    Len,
    Concat,
    Append,
    Head,
    Tail,
    SubSeq,
    SelectSeq,
    // FiniteSets.
    IsFiniteSet,
    Cardinality,
    // TLC.
    Print,
    PrintT,
    Assert,
    JavaTime,
    SingletonFn,
    MergeFn,
    Permutations,
    SortSeq,
    RandomElement,
    ToString,
    TLCEval,
}

impl Builtin {
    /// How many arguments it takes.
    pub fn arity(self) -> usize {
        use Builtin::*;
        match self {
            Boolean | StringSet | Nat | Int | JavaTime => 0,
            Not | Powerset | BigUnion | Domain | Neg | Seq | Len | Head | Tail | IsFiniteSet
            | Cardinality | PrintT | Permutations | RandomElement | ToString | TLCEval => 1,
            SubSeq => 3,
            _ => 2,
        }
    }

    /// The built-ins TLA+ defines without any module.
    pub fn core(name: &str) -> Option<Builtin> {
        use Builtin::*;
        Some(match name {
            "~" => Not,
            "=>" => Implies,
            "<=>" => Equiv,
            "=" => Eq,
            "#" => Neq,
            "\\in" => In,
            "\\notin" => NotIn,
            "\\subseteq" => Subseteq,
            "\\subset" => ProperSubset,
            "\\supseteq" => Supseteq,
            "\\supset" => ProperSupset,
            "\\cup" => Cup,
            "\\cap" => Cap,
            "\\" => SetMinus,
            "SUBSET" => Powerset,
            "UNION" => BigUnion,
            "DOMAIN" => Domain,
            "BOOLEAN" => Boolean,
            "STRING" => StringSet,
            _ => return None,
        })
    }

    /// The operators a standard module defines, or `None` if `module` isn't one spock builds in.
    pub fn standard_module(module: &str) -> Option<&'static [(&'static str, Builtin)]> {
        use Builtin::*;
        const NATURALS: &[(&str, Builtin)] = &[
            ("+", Plus),
            ("-", Minus),
            ("*", Times),
            ("^", Exp),
            ("\\div", Div),
            ("%", Mod),
            ("<", Lt),
            (">", Gt),
            ("<=", Le),
            (">=", Ge),
            ("..", Range),
            ("Nat", Nat),
        ];
        const INTEGERS: &[(&str, Builtin)] = &[
            ("+", Plus),
            ("-", Minus),
            ("*", Times),
            ("^", Exp),
            ("\\div", Div),
            ("%", Mod),
            ("<", Lt),
            (">", Gt),
            ("<=", Le),
            (">=", Ge),
            ("..", Range),
            ("Nat", Nat),
            ("Int", Int),
            ("-.", Neg),
        ];
        const SEQUENCES: &[(&str, Builtin)] = &[
            ("Seq", Seq),
            ("Len", Len),
            ("\\o", Concat),
            ("Append", Append),
            ("Head", Head),
            ("Tail", Tail),
            ("SubSeq", SubSeq),
            ("SelectSeq", SelectSeq),
        ];
        const FINITE_SETS: &[(&str, Builtin)] =
            &[("IsFiniteSet", IsFiniteSet), ("Cardinality", Cardinality)];
        const TLC: &[(&str, Builtin)] = &[
            ("Print", Print),
            ("PrintT", PrintT),
            ("Assert", Assert),
            ("JavaTime", JavaTime),
            (":>", SingletonFn),
            ("@@", MergeFn),
            ("Permutations", Permutations),
            ("SortSeq", SortSeq),
            ("RandomElement", RandomElement),
            ("ToString", ToString),
            ("TLCEval", TLCEval),
        ];
        match module {
            "Naturals" => Some(NATURALS),
            "Integers" => Some(INTEGERS),
            "Sequences" => Some(SEQUENCES),
            "FiniteSets" => Some(FINITE_SETS),
            "TLC" => Some(TLC),
            _ => None,
        }
    }
}
