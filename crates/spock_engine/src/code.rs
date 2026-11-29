//! The compiled program: register bytecode over words (RFD0004).
//!
//! A walk of `Init` or `Next` is code with explicit loops and branches. Each way an action
//! can still hold continues by `Call`ing the code for the rest of it, a subroutine compiled
//! once for each set of variables assigned when it is reached, and `Emit` hands a finished
//! state to the search. Registers, iterators and builders are never shared by two places in
//! the code, and compiled code never recurses, so a continuation reads the bindings of the
//! loops around the code that called it.

use std::sync::Arc;

use spock_eval::ir::{Binder, Builtin, Expr, LocalId, OpId, Param};

use crate::{
    rt::{Arith, SetOp},
    word::Word,
};

pub(crate) type Reg = u32;

/// A position in the code: an index into the label table while compiling, an instruction
/// index once the code is finished.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Label(pub u32);

#[derive(Clone, Copy, Debug)]
pub(crate) enum Op1 {
    Not,
    Neg,
    Normalize,
    /// The set as one that can be enumerated: an enumerated set or an interval as it is,
    /// another lazy set enumerated.
    Elems,
    Domain,
    Cardinality,
    IsFiniteSet,
    /// An enumerated set or an interval: TLC's `Reducible`.
    IsEnumerated,
    IsSet,
    IsFunction,
    /// A tuple's length, or -1 for anything else.
    TupleLen,
    /// A record's number of fields, or -1 for anything else.
    RecordLen,
    BigUnion,
    Powerset,
    Seqs,
    Len,
    Head,
    Tail,
    Permutations,
    ToString,
    PrintT,
    RandomElement,
    /// Fails unless the word is a function, as `EXCEPT` does.
    RequireFunction,
    JavaTime,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Op2 {
    Eq,
    Neq,
    Equiv,
    Arith(Arith),
    Lt,
    Gt,
    Le,
    Ge,
    /// Whether `a` is in the set `b`.
    In,
    /// The `b`th element of the enumerated set or interval `a`, from 0.
    ElemAt,
    /// Whether every element of `a` is in `b`.
    Subseteq,
    Set(SetOp),
    Apply,
    InDomain,
    Range,
    Append,
    Concat,
    SingletonFn,
    MergeFn,
    /// `[a -> b]`.
    Functions,
    /// `Print(a, b)`: prints `a`, is `b`.
    Print,
    /// `Assert(a, b)`.
    Assert,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Op3 {
    /// `[a EXCEPT ![b] = c]`.
    Except,
    SubSeq,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Order {
    Forward,
    /// The first element, then the last back to the second: how TLC walks `\A` in an
    /// action (`Tool.getNextStates`).
    Walk,
    /// A function's values, in argument order.
    Values,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Build {
    /// Sorted, without duplicates.
    Set,
    /// Already sorted and without duplicates: a filter of a set.
    SortedSet,
    Seq,
    /// Alternating arguments and values, made canonical.
    Function,
    /// `s \X t`: the sets.
    Product,
    /// `[a : s]`: alternating names and sets, sorted by name.
    Records,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Inst {
    Const {
        dst: Reg,
        w: Word,
    },
    Move {
        dst: Reg,
        src: Reg,
    },
    LoadCur {
        dst: Reg,
        var: u32,
    },
    /// The state being built: the next state, or an initial state.
    LoadNext {
        dst: Reg,
        var: u32,
    },
    StoreNext {
        var: u32,
        src: Reg,
    },
    Jump {
        to: Label,
    },
    /// Jumps if `cond` is `when`. Fails unless `cond` is a boolean.
    Test {
        cond: Reg,
        when: bool,
        to: Label,
    },
    Call {
        to: Label,
    },
    Ret,
    /// A state found: the state being built, with the variables `masks[mask]` lists taken
    /// from the current state.
    Emit {
        mask: u32,
    },
    Fail {
        message: u32,
    },
    /// Fails with `messages[template]`, its `{}` replaced by the value.
    FailWith {
        template: u32,
        value: Reg,
    },
    IterStart {
        it: u32,
        set: Reg,
        order: Order,
    },
    IterNext {
        it: u32,
        dst: Reg,
        done: Label,
    },
    BuildStart {
        b: u32,
    },
    BuildPush {
        b: u32,
        src: Reg,
    },
    BuildFinish {
        b: u32,
        dst: Reg,
        kind: Build,
    },
    Op1 {
        op: Op1,
        dst: Reg,
        a: Reg,
    },
    Op2 {
        op: Op2,
        dst: Reg,
        a: Reg,
        b: Reg,
    },
    Op3 {
        op: Op3,
        dst: Reg,
        a: Reg,
        b: Reg,
        c: Reg,
    },
    /// `src`, a tuple of `n` elements, into `dst..dst + n`. Fails otherwise, with
    /// `messages[template]`.
    Destructure {
        src: Reg,
        dst: Reg,
        n: u32,
        template: u32,
    },
    /// Jumps to `hit` with the remembered value in `dst`, if there is one.
    CacheGet {
        slot: u32,
        dst: Reg,
        hit: Label,
    },
    CacheSet {
        slot: u32,
        src: Reg,
    },
    CacheClear {
        slot: u32,
    },
    /// The interpreter evaluates `leaves[leaf]`.
    Leaf {
        leaf: u32,
        dst: Reg,
    },
}

impl Inst {
    fn labels(&mut self) -> Option<&mut Label> {
        match self {
            Inst::Jump { to } | Inst::Test { to, .. } | Inst::Call { to } => Some(to),
            Inst::IterNext { done, .. } => Some(done),
            Inst::CacheGet { hit, .. } => Some(hit),
            _ => None,
        }
    }
}

/// Which state a variable is read from.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Src {
    /// No state: reading a variable fails.
    None,
    /// The current state, complete.
    Cur,
    /// The state being built, with these variables assigned.
    Next(u64),
}

/// How the interpreter binds a local for a leaf, from the compiled code's registers.
pub(crate) enum Recipe {
    Reg(Reg),
    Const(Word),
    /// An argument or a `LET` definition, evaluated where the interpreter uses it, unless the
    /// compiled code has already put its value in the cache slot `cached`.
    Thunk {
        expr: &'static Expr,
        env: Arc<[(LocalId, Recipe)]>,
        cached: Option<u32>,
    },
    User(OpId, Vec<Recipe>),
    Builtin(Builtin),
    Closure {
        params: &'static [Param],
        body: &'static Expr,
        self_id: Option<LocalId>,
        env: Arc<[(LocalId, Recipe)]>,
    },
    FnDef {
        binders: &'static [Binder],
        recursive: bool,
        body: &'static Expr,
        self_id: LocalId,
        env: Arc<[(LocalId, Recipe)]>,
    },
}

/// An expression the interpreter evaluates for the compiled code.
pub(crate) struct Leaf {
    pub expr: &'static Expr,
    /// Outermost first.
    pub locals: Arc<[(LocalId, Recipe)]>,
    pub cur: Src,
    pub next: Src,
}

/// A compiled check, or walk: where it starts, the register its value is left in, and the
/// cache slots it uses, cleared when it starts.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Entry {
    pub at: Label,
    pub result: Reg,
    pub slots: (u32, u32),
}

#[derive(Default)]
pub(crate) struct Code {
    pub insts: Vec<Inst>,
    pub labels: Vec<u32>,
    pub leaves: Vec<Leaf>,
    pub masks: Vec<Vec<u32>>,
    pub messages: Vec<String>,
    pub regs: u32,
    pub iters: u32,
    pub builders: u32,
    pub slots: u32,
}

impl Code {
    /// Replaces labels with the positions they name.
    pub fn resolve(&mut self) {
        let labels = std::mem::take(&mut self.labels);
        for inst in &mut self.insts {
            if let Some(label) = inst.labels() {
                *label = Label(labels[label.0 as usize]);
            }
        }
        self.labels = labels;
    }

    pub fn pos(&self, label: Label) -> usize {
        self.labels[label.0 as usize] as usize
    }
}
