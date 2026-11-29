//! Compiles a model to bytecode (RFD0004): its initial predicate and next-state relation to
//! walks, and its checks to expressions.
//!
//! The compiler mirrors the interpreter case by case, so the compiled engine finds the same
//! states in the same order and fails with the same errors: `walk` is `enumerate.rs`'s
//! `states`, `proceed` its `proceed`, and `expr` is `eval.rs`'s `eval`. What it doesn't
//! compile, the interpreter evaluates (a leaf); a model whose walk it can't compile exactly
//! is checked by the interpreter instead ([`Unsupported`]).
//!
//! Operators are inlined, and their arguments passed by name: an argument is compiled where
//! it is used, and remembered there while the states it reads can't change, as the
//! interpreter remembers a thunk's value. Which variables are assigned is known at every
//! point of a walk, because the code after an assignment is compiled for the variables
//! assigned by then.

use std::{collections::HashMap, rc::Rc, sync::Arc};

use spock_eval::{
    Cx, Env, Interp, Model,
    env::{OpVal, Slot},
    ir::*,
    level::any_child,
    value::Value,
};

use crate::{
    code::*,
    convert::to_word,
    rt::{Arith, Heap, SetOp},
    word::Word,
};

/// Why the compiled engine can't check a model exactly, so the interpreter checks it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unsupported(pub String);

impl std::fmt::Display for Unsupported {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

type CResult<T> = Result<T, Unsupported>;

fn unsupported<T>(what: impl Into<String>) -> CResult<T> {
    Err(Unsupported(what.into()))
}

/// The most instructions a model compiles to: inlining can grow code, and past this the
/// interpreter is the better engine.
const MAX_INSTS: usize = 4_000_000;

/// The most bindings of a `\A` in an action whose body may hold more than once: such a
/// `\A` is compiled once for each number of bindings up to this.
pub(crate) const MAX_UNROLLED: usize = 8;

/// The error compiled code fails with where a `\A` has more bindings than that, which the
/// search turns into [`Unsupported`].
pub(crate) const UNROLLED: &str =
    "the compiled engine walks \\A in an action over at most 8 bindings";

// The compile-time environment: what each local is bound to.

#[derive(Clone, Default)]
struct CEnv(Option<Rc<CNode>>);

struct CNode {
    id: LocalId,
    bind: Bind,
    next: CEnv,
}

impl CEnv {
    fn push(&self, id: LocalId, bind: Bind) -> CEnv {
        CEnv(Some(Rc::new(CNode { id, bind, next: self.clone() })))
    }

    fn get(&self, id: LocalId) -> Option<&Bind> {
        let mut node = self.0.as_deref();
        while let Some(n) = node {
            if n.id == id {
                return Some(&n.bind);
            }
            node = n.next.0.as_deref();
        }
        None
    }

    /// Innermost first.
    fn bindings(&self) -> Vec<(LocalId, &Bind)> {
        let mut out = Vec::new();
        let mut node = self.0.as_deref();
        while let Some(n) = node {
            out.push((n.id, &n.bind));
            node = n.next.0.as_deref();
        }
        out
    }
}

#[derive(Clone)]
enum Bind {
    Reg(Reg),
    Const(Word),
    /// An argument or a `LET` definition without parameters, compiled where it is used.
    Thunk(Rc<CThunk>),
    Op(Rc<COp>),
    FnDef(Rc<CFnDef>),
}

struct CThunk {
    expr: &'static Expr,
    env: CEnv,
    /// Two cache slots: for its value outside a prime, and inside one.
    slots: u32,
    id: usize,
}

enum COp {
    User { op: OpId, leading: Vec<Bind> },
    Builtin(Builtin),
    Closure { params: &'static [Param], body: &'static Expr, env: CEnv, self_id: Option<LocalId> },
}

struct CFnDef {
    binders: &'static [Binder],
    recursive: bool,
    body: &'static Expr,
    env: CEnv,
    self_id: LocalId,
}

/// A function TLC walks into, rather than building it (`enumerate.rs`'s `Lambda`).
struct CLambda {
    binders: &'static [Binder],
    body: &'static Expr,
    env: CEnv,
    recursive: bool,
}

enum Lambda {
    /// Not a function TLC walks into: the application is a guard.
    Guard,
    Walk(CLambda),
    /// In an initial predicate: walked unless its domains are enumerated, which only the
    /// values can tell.
    Dynamic(CLambda),
}

// The states an expression reads.

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Run {
    Init,
    Next,
    Check,
}

#[derive(Clone, Copy, Debug)]
struct Cxs {
    cur: Src,
    next: Src,
    run: Run,
    primed: bool,
}

impl Cxs {
    fn primed(self) -> Option<Cxs> {
        match self.next {
            Src::None => None,
            next => Some(Cxs { cur: next, next: Src::None, run: self.run, primed: true }),
        }
    }
}

// Walks: the conjuncts still to walk, and where a walk ends.

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mode {
    Init,
    Next,
}

enum CAct {
    Pred(&'static Expr, CEnv),
    /// `<<A>>_v`'s `v' # v`, checked once `A` is.
    Changed(&'static Expr, CEnv),
}

struct ActNode {
    id: usize,
    act: CAct,
    next: Acts,
}

type Acts = Option<Rc<ActNode>>;

/// What happens when a walk holds to its end.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Term {
    /// A state is found.
    Emit,
    /// A guard held: `\A`'s body, for one binding. `no` is where it failed.
    Guard { yes: Label, no: Label },
}

#[derive(Clone)]
struct K {
    acts: Acts,
    term: Term,
}

enum UItem {
    Var(usize),
    Expr(&'static Expr, CEnv),
}

/// The compiled checks and walks of a model.
pub(crate) struct Program {
    pub init: Entry,
    pub next: Entry,
    pub invariants: Vec<(String, Entry)>,
    pub implied_inits: Vec<(String, Entry)>,
    pub implied_actions: Vec<(String, Entry)>,
    pub constraints: Vec<(String, Entry)>,
    pub action_constraints: Vec<(String, Entry)>,
}

/// Compiles the model. Constants are evaluated by the interpreter and interned in `heap`.
pub(crate) fn compile(model: &Model, heap: &mut Heap) -> CResult<(Code, Program)> {
    let vars = model.interp.program.vars.len();
    if vars > 64 {
        return unsupported(format!("a model with {vars} variables"));
    }
    if !model.symmetry.is_empty() || model.view.is_some() {
        return unsupported("SYMMETRY and VIEW");
    }
    let Some((next, next_env)) = &model.next else {
        return unsupported("a model without a next-state relation");
    };
    let mut c = Compiler {
        interp: &model.interp,
        heap,
        code: Code::default(),
        vars,
        all: if vars == 64 { u64::MAX } else { (1 << vars) - 1 },
        mode: Mode::Init,
        conts: HashMap::new(),
        pending: Vec::new(),
        stack: Vec::new(),
        ids: 0,
        globals: HashMap::new(),
        folded: HashMap::new(),
        folded_sets: HashMap::new(),
        reads_next: HashMap::new(),
        messages: HashMap::new(),
        masks: HashMap::new(),
        to_clear: Vec::new(),
    };
    let init = c.program(Mode::Init, |c| {
        let mut acts = None;
        for (expr, env) in model.init.iter().rev() {
            let env = c.env_of(env)?;
            acts = c.cons(CAct::Pred(expr, env), acts);
        }
        let k = K { acts, term: Term::Emit };
        match &k.acts {
            None => c.emit_state(0),
            Some(_) => c.proceed_body(&k, 0)?,
        }
        Ok(c.reg())
    })?;
    let next = c.program(Mode::Next, |c| {
        let env = c.env_of(next_env)?;
        c.walk(next, &env, &K { acts: None, term: Term::Emit }, 0)?;
        Ok(c.reg())
    })?;
    let state = Cxs { cur: Src::Cur, next: Src::None, run: Run::Check, primed: false };
    let step = Cxs { cur: Src::Cur, next: Src::Next(c.all), run: Run::Check, primed: false };
    let invariants = c.checks(&model.invariants, state)?;
    let implied_inits = c.checks(&model.implied_inits, state)?;
    let implied_actions = c.checks(&model.implied_actions, step)?;
    let constraints = c.checks(&model.constraints, state)?;
    let action_constraints = c.checks(&model.action_constraints, step)?;
    c.code.resolve();
    let program = Program {
        init,
        next,
        invariants,
        implied_inits,
        implied_actions,
        constraints,
        action_constraints,
    };
    Ok((c.code, program))
}

/// What [`Compiler::nested`] does for each combination of bound elements.
type NestedBody<'a, 'm, 'h, 's> =
    &'a mut dyn FnMut(&mut Compiler<'m, 'h, 's>, &CEnv, &[Reg]) -> CResult<()>;

struct Compiler<'m, 'h, 's> {
    interp: &'m Interp,
    heap: &'h mut Heap<'s>,
    code: Code,
    vars: usize,
    all: u64,
    mode: Mode,
    /// The code that proceeds with a list of conjuncts, by the list, the variables assigned
    /// and where the walk ends.
    conts: HashMap<(usize, u64, Term), Label>,
    pending: Vec<(Label, K, u64)>,
    /// The operators and closures being inlined, so recursion is noticed.
    stack: Vec<usize>,
    ids: usize,
    globals: HashMap<(OpId, bool), u32>,
    folded: HashMap<OpId, Result<Word, String>>,
    /// Constant sets in a membership test, folded once, by the expression's address.
    folded_sets: HashMap<usize, Result<Word, String>>,
    reads_next: HashMap<usize, bool>,
    messages: HashMap<String, u32>,
    masks: HashMap<u64, u32>,
    /// Cache slots of thunks just bound, to clear where the binding is made.
    to_clear: Vec<u32>,
}

const CLOSURE: usize = 1 << 63;

fn bit(var: usize) -> u64 {
    1 << var
}

impl<'m, 'h, 's> Compiler<'m, 'h, 's> {
    // Emitting code.

    fn reg(&mut self) -> Reg {
        self.regs(1)
    }

    fn regs(&mut self, n: u32) -> Reg {
        let r = self.code.regs;
        self.code.regs += n;
        r
    }

    fn label(&mut self) -> Label {
        self.code.labels.push(u32::MAX);
        Label(self.code.labels.len() as u32 - 1)
    }

    fn place(&mut self, l: Label) {
        self.code.labels[l.0 as usize] = self.code.insts.len() as u32;
    }

    fn emit(&mut self, inst: Inst) {
        self.code.insts.push(inst);
    }

    fn jump(&mut self, to: Label) {
        self.emit(Inst::Jump { to });
    }

    fn test(&mut self, cond: Reg, when: bool, to: Label) {
        self.emit(Inst::Test { cond, when, to });
    }

    fn message(&mut self, m: String) -> u32 {
        if let Some(i) = self.messages.get(&m) {
            return *i;
        }
        let i = self.code.messages.len() as u32;
        self.code.messages.push(m.clone());
        self.messages.insert(m, i);
        i
    }

    /// Fails here. Returns a register for the value the failing expression would have had.
    fn fail(&mut self, m: impl Into<String>) -> Reg {
        let message = self.message(m.into());
        self.emit(Inst::Fail { message });
        self.reg()
    }

    fn konst(&mut self, w: Word) -> Reg {
        let dst = self.reg();
        self.emit(Inst::Const { dst, w });
        dst
    }

    fn set_to(&mut self, dst: Reg, w: Word) {
        self.emit(Inst::Const { dst, w });
    }

    fn mov(&mut self, dst: Reg, src: Reg) {
        self.emit(Inst::Move { dst, src });
    }

    fn op1(&mut self, op: Op1, a: Reg) -> Reg {
        let dst = self.reg();
        self.emit(Inst::Op1 { op, dst, a });
        dst
    }

    fn op2(&mut self, op: Op2, a: Reg, b: Reg) -> Reg {
        let dst = self.reg();
        self.emit(Inst::Op2 { op, dst, a, b });
        dst
    }

    fn op3(&mut self, op: Op3, a: Reg, b: Reg, c: Reg) -> Reg {
        let dst = self.reg();
        self.emit(Inst::Op3 { op, dst, a, b, c });
        dst
    }

    fn iter(&mut self) -> u32 {
        self.code.iters += 1;
        self.code.iters - 1
    }

    fn builder(&mut self) -> u32 {
        self.code.builders += 1;
        self.code.builders - 1
    }

    fn id(&mut self) -> usize {
        self.ids += 1;
        self.ids
    }

    fn budget(&self) -> CResult<()> {
        if self.code.insts.len() > MAX_INSTS {
            return unsupported("the compiled code would be too large");
        }
        Ok(())
    }

    fn mask(&mut self, vars: u64) -> u32 {
        if let Some(i) = self.masks.get(&vars) {
            return *i;
        }
        let i = self.code.masks.len() as u32;
        self.code
            .masks
            .push((0..self.vars as u32).filter(|v| vars & bit(*v as usize) != 0).collect());
        self.masks.insert(vars, i);
        i
    }

    fn flush_clears(&mut self) {
        for slot in std::mem::take(&mut self.to_clear) {
            self.emit(Inst::CacheClear { slot });
        }
    }

    // Programs.

    fn program(
        &mut self,
        mode: Mode,
        body: impl FnOnce(&mut Self) -> CResult<Reg>,
    ) -> CResult<Entry> {
        self.mode = mode;
        self.conts.clear();
        self.globals.clear();
        let first_slot = self.code.slots;
        let at = self.label();
        self.place(at);
        let result = body(self)?;
        self.flush_clears();
        self.emit(Inst::Ret);
        while let Some((label, k, s)) = self.pending.pop() {
            self.place(label);
            self.proceed_body(&k, s)?;
            match k.term {
                Term::Emit => self.emit(Inst::Ret),
                Term::Guard { no, .. } => self.jump(no),
            }
        }
        Ok(Entry { at, result, slots: (first_slot, self.code.slots) })
    }

    fn checks(&mut self, checks: &[spock_eval::Check], cx: Cxs) -> CResult<Vec<(String, Entry)>> {
        let mut out = Vec::with_capacity(checks.len());
        for check in checks {
            let entry = self.program(Mode::Next, |c| {
                let env = c.env_of(&check.env)?;
                c.expr(check.expr, &env, cx)
            })?;
            out.push((check.name.clone(), entry));
        }
        Ok(out)
    }

    // Environments.

    fn env_of(&mut self, env: &Env) -> CResult<CEnv> {
        let mut out = CEnv::default();
        for (id, slot) in env.bindings().into_iter().rev() {
            let bind = self.slot_bind(slot)?;
            out = out.push(id, bind);
        }
        Ok(out)
    }

    fn slot_bind(&mut self, slot: &Slot) -> CResult<Bind> {
        Ok(match slot {
            Slot::Value(v) => match to_word(self.heap, v) {
                Ok(w) => Bind::Const(w),
                Err(err) => return unsupported(format!("a constant spock can't represent: {err}")),
            },
            Slot::Thunk(t) => {
                let env = self.env_of(&t.env)?;
                self.thunk(t.expr, &env)
            }
            Slot::Op(op) => Bind::Op(Rc::new(match op {
                OpVal::User { op, leading } => {
                    let leading =
                        leading.iter().map(|s| self.slot_bind(s)).collect::<CResult<_>>()?;
                    COp::User { op: *op, leading }
                }
                OpVal::Builtin(b) => COp::Builtin(*b),
                OpVal::Closure(c) => COp::Closure {
                    params: c.params,
                    body: c.body,
                    env: self.env_of(&c.env)?,
                    self_id: c.self_id,
                },
            })),
            Slot::FnDef(f) => Bind::FnDef(Rc::new(CFnDef {
                binders: f.binders,
                recursive: f.recursive,
                body: f.body,
                env: self.env_of(&f.env)?,
                self_id: f.self_id,
            })),
        })
    }

    fn thunk(&mut self, expr: &'static Expr, env: &CEnv) -> Bind {
        let slots = self.code.slots;
        self.code.slots += 2;
        self.to_clear.extend([slots, slots + 1]);
        let id = self.id();
        Bind::Thunk(Rc::new(CThunk { expr, env: env.clone(), slots, id }))
    }

    /// What a parameter is bound to for an argument (`Interp::arg_slot`), or the error
    /// binding it is.
    fn arg_bind(&mut self, param: Param, arg: &'static Expr, env: &CEnv) -> Result<Bind, String> {
        Ok(match arg {
            Expr::OpArg(r) => Bind::Op(self.op_ref(r, env)?),
            Expr::Local(id) => match env.get(*id) {
                Some(bind) => bind.clone(),
                None => return Err("internal error: an unbound local".into()),
            },
            _ if param.arity > 0 => return Err("expected an operator as an argument".into()),
            Expr::Value(v) => match to_word(self.heap, v) {
                Ok(w) => Bind::Const(w),
                Err(err) => return Err(err.to_string()),
            },
            _ => self.thunk(arg, env),
        })
    }

    fn op_ref(&mut self, r: &'static OpRef, env: &CEnv) -> Result<Rc<COp>, String> {
        Ok(match r {
            OpRef::User { op, leading } => {
                let mut binds = Vec::with_capacity(leading.len());
                for e in leading {
                    binds.push(self.arg_bind(Param { id: 0, arity: 0 }, e, env)?);
                }
                Rc::new(COp::User { op: *op, leading: binds })
            }
            OpRef::Builtin(b) => Rc::new(COp::Builtin(*b)),
            OpRef::Local(id) => match env.get(*id) {
                Some(Bind::Op(op)) => op.clone(),
                _ => return Err("expected an operator as an argument".into()),
            },
            OpRef::Lambda { params, body } => {
                Rc::new(COp::Closure { params, body, env: env.clone(), self_id: None })
            }
        })
    }

    /// Binds `params` to `args` on top of `base`. An argument that can't be bound fails
    /// here when `emit`; otherwise its parameter is left unbound, for analyses.
    fn bind_params(
        &mut self,
        base: CEnv,
        params: &[Param],
        args: &'static [Expr],
        env: &CEnv,
        emit: bool,
    ) -> CEnv {
        let mut callee = base;
        for (p, a) in params.iter().zip(args) {
            match self.arg_bind(*p, a, env) {
                Ok(bind) => callee = callee.push(p.id, bind),
                Err(m) if emit => {
                    self.fail(m);
                }
                Err(_) => {}
            }
        }
        if emit {
            self.flush_clears();
        }
        callee
    }

    fn callee_env(&mut self, op: OpId, args: &'static [Expr], env: &CEnv, emit: bool) -> CEnv {
        let params = &self.interp.program.ops[op].params;
        self.bind_params(CEnv::default(), params, args, env, emit)
    }

    fn bind_let(&mut self, defs: &'static [LetDef], env: &CEnv, emit: bool) -> CEnv {
        let mut env = env.clone();
        for def in defs {
            let bind = if let Some(spec) = &def.function {
                Bind::FnDef(Rc::new(CFnDef {
                    binders: &spec.binders,
                    recursive: spec.recursive,
                    body: &def.body,
                    env: env.clone(),
                    self_id: def.id,
                }))
            } else if def.params.is_empty() {
                self.thunk(&def.body, &env)
            } else {
                Bind::Op(Rc::new(COp::Closure {
                    params: &def.params,
                    body: &def.body,
                    env: env.clone(),
                    self_id: Some(def.id),
                }))
            };
            env = env.push(def.id, bind);
        }
        if emit {
            self.flush_clears();
        }
        env
    }

    /// The environment and body an operator value's application is walked in
    /// (`Interp::op_val_action`), and its key for noticing recursion. `None` for a built-in
    /// or a function definition.
    fn op_action(
        &mut self,
        op: &Rc<COp>,
        args: &'static [Expr],
        env: &CEnv,
        emit: bool,
    ) -> Option<(CEnv, &'static Expr, usize)> {
        match &**op {
            COp::Builtin(_) => None,
            COp::User { op: id, leading } => {
                let def = &self.interp.program.ops[*id];
                let mut callee = CEnv::default();
                for (p, b) in def.params.iter().zip(leading) {
                    callee = callee.push(p.id, b.clone());
                }
                let rest = &def.params[leading.len().min(def.params.len())..];
                let callee = self.bind_params(callee, rest, args, env, emit);
                matches!(def.kind, OpKind::Operator).then_some((callee, &def.body, *id))
            }
            COp::Closure { params, body, env: defined, self_id } => {
                let mut callee = defined.clone();
                if let Some(id) = self_id {
                    callee = callee.push(*id, Bind::Op(op.clone()));
                }
                let callee = self.bind_params(callee, params, args, env, emit);
                Some((callee, *body, CLOSURE | (*body as *const Expr as usize)))
            }
        }
    }

    // Reading states.

    fn walk_cx(&self, assigned: u64) -> Cxs {
        match self.mode {
            Mode::Init => {
                Cxs { cur: Src::Next(assigned), next: Src::None, run: Run::Init, primed: false }
            }
            Mode::Next => {
                Cxs { cur: Src::Cur, next: Src::Next(assigned), run: Run::Next, primed: false }
            }
        }
    }

    fn read(&mut self, src: Src, var: usize, primed: bool) -> Reg {
        let name = self.interp.program.vars[var];
        let tick = if primed { "'" } else { "" };
        match src {
            Src::Cur => {
                let dst = self.reg();
                self.emit(Inst::LoadCur { dst, var: var as u32 });
                dst
            }
            Src::Next(assigned) if assigned & bit(var) != 0 => {
                let dst = self.reg();
                self.emit(Inst::LoadNext { dst, var: var as u32 });
                dst
            }
            Src::Next(_) => self.fail(format!("{name}{tick} is read before it is assigned")),
            Src::None if primed => self.fail(format!("{name}' where there is no next state")),
            Src::None => self.fail(format!("variable {name} in a constant expression")),
        }
    }

    // Expressions.

    fn value(&mut self, v: &Value) -> Reg {
        match to_word(self.heap, v) {
            Ok(w) => self.konst(w),
            Err(err) => self.fail(err.to_string()),
        }
    }

    fn expr(&mut self, e: &'static Expr, env: &CEnv, cx: Cxs) -> CResult<Reg> {
        self.budget()?;
        Ok(match e {
            Expr::Value(v) => self.value(v),
            Expr::Var(i) => self.read(cx.cur, *i, false),
            Expr::PrimedVar(i) => self.read(cx.next, *i, true),
            Expr::Prime(inner) => match cx.primed() {
                Some(primed) => self.expr(inner, env, primed)?,
                None => self.fail("a primed expression where there is no next state"),
            },
            Expr::Local(id) => self.local(*id, env, cx)?,
            Expr::CallLocal(id, args) => match env.get(*id).cloned() {
                Some(Bind::Op(op)) => self.call_op(&op, args, env, cx, e)?,
                _ => self.fail("internal error: a local operator that isn't one"),
            },
            Expr::Call(op, args) => self.call(*op, args, env, cx, e)?,
            Expr::ApplyFnDef(op, leading, arg) => {
                self.apply_fn_def(*op, leading, arg, env, cx, e)?
            }
            Expr::Builtin(b, args) => self.builtin(*b, args, env, cx, e)?,
            Expr::OpArg(_) => self.fail("an operator where a value was expected"),
            Expr::And(items) => self.all_res(|c, f| {
                for item in items {
                    let r = c.expr(item, env, cx)?;
                    c.test(r, false, f);
                }
                Ok(())
            })?,
            Expr::Or(items) => self.any_res(|c, t| {
                for item in items {
                    let r = c.expr(item, env, cx)?;
                    c.test(r, true, t);
                }
                Ok(())
            })?,
            Expr::If(cond, then, other) => {
                let (res, f, end) = (self.reg(), self.label(), self.label());
                let c = self.expr(cond, env, cx)?;
                self.test(c, false, f);
                let t = self.expr(then, env, cx)?;
                self.mov(res, t);
                self.jump(end);
                self.place(f);
                let o = self.expr(other, env, cx)?;
                self.mov(res, o);
                self.place(end);
                res
            }
            Expr::Case(arms, other) => {
                let (res, end) = (self.reg(), self.label());
                for (guard, body) in arms {
                    let next = self.label();
                    let g = self.expr(guard, env, cx)?;
                    self.test(g, false, next);
                    let b = self.expr(body, env, cx)?;
                    self.mov(res, b);
                    self.jump(end);
                    self.place(next);
                }
                match other {
                    Some(other) => {
                        let o = self.expr(other, env, cx)?;
                        self.mov(res, o);
                    }
                    None => {
                        self.fail("no CASE arm applies");
                    }
                }
                self.place(end);
                res
            }
            Expr::Let(defs, body) => {
                let env = self.bind_let(defs, env, true);
                self.expr(body, &env, cx)?
            }
            Expr::Forall(binders, body) => self.quantifier(binders, body, env, cx, true)?,
            Expr::Exists(binders, body) => self.quantifier(binders, body, env, cx, false)?,
            Expr::Choose(binder, body) => {
                let set = self.binder_set(binder, env, cx)?;
                let (res, found) = (self.reg(), self.label());
                self.each(set, Order::Forward, |c, x, _| {
                    let env = c.bind_pattern(env, &binder.pattern, x);
                    let p = c.expr(body, &env, cx)?;
                    let skip = c.label();
                    c.test(p, false, skip);
                    c.mov(res, x);
                    c.jump(found);
                    c.place(skip);
                    Ok(())
                })?;
                self.fail("CHOOSE found no element that satisfies its predicate");
                self.place(found);
                res
            }
            Expr::SetEnum(items) => {
                let b = self.builder();
                self.emit(Inst::BuildStart { b });
                for item in items {
                    let r = self.expr(item, env, cx)?;
                    let r = self.op1(Op1::Normalize, r);
                    self.emit(Inst::BuildPush { b, src: r });
                }
                self.finish(b, Build::Set)
            }
            Expr::SetFilter(binder, pred) => {
                let set = self.binder_set(binder, env, cx)?;
                let b = self.builder();
                self.emit(Inst::BuildStart { b });
                self.each(set, Order::Forward, |c, x, _| {
                    let env = c.bind_pattern(env, &binder.pattern, x);
                    let p = c.expr(pred, &env, cx)?;
                    let skip = c.label();
                    c.test(p, false, skip);
                    c.emit(Inst::BuildPush { b, src: x });
                    c.place(skip);
                    Ok(())
                })?;
                self.finish(b, Build::SortedSet)
            }
            Expr::SetMap(body, binders) => {
                let sets = self.binder_sets(binders, env, cx)?;
                let b = self.builder();
                self.emit(Inst::BuildStart { b });
                self.nested(binders, &sets, env, &mut Vec::new(), &mut |c, env, _| {
                    let r = c.expr(body, env, cx)?;
                    let r = c.op1(Op1::Normalize, r);
                    c.emit(Inst::BuildPush { b, src: r });
                    Ok(())
                })?;
                self.finish(b, Build::Set)
            }
            Expr::Tuple(items) => {
                let mut regs = Vec::with_capacity(items.len());
                for item in items {
                    let r = self.expr(item, env, cx)?;
                    regs.push(self.op1(Op1::Normalize, r));
                }
                self.tuple(&regs)
            }
            Expr::FnCons(binders, body) => self.materialize(binders, body, env, cx)?,
            Expr::FnApply(f, arg) => self.fn_apply(f, arg, env, cx, e)?,
            Expr::FnSet(s, t) => {
                let (s, t) = (self.expr(s, env, cx)?, self.expr(t, env, cx)?);
                self.op2(Op2::Functions, s, t)
            }
            Expr::Record(fields) => {
                let mut regs = Vec::with_capacity(fields.len());
                for (_, value) in fields {
                    let r = self.expr(value, env, cx)?;
                    regs.push(self.op1(Op1::Normalize, r));
                }
                let b = self.builder();
                self.emit(Inst::BuildStart { b });
                for ((name, _), r) in fields.iter().zip(regs) {
                    let k = self.konst(Word::str(name));
                    self.emit(Inst::BuildPush { b, src: k });
                    self.emit(Inst::BuildPush { b, src: r });
                }
                self.finish(b, Build::Function)
            }
            Expr::RecordSet(fields) => {
                let mut sets = Vec::with_capacity(fields.len());
                for (name, set) in fields {
                    sets.push((*name, self.expr(set, env, cx)?));
                }
                sets.sort_by(|a, b| a.0.cmp(b.0));
                let b = self.builder();
                self.emit(Inst::BuildStart { b });
                for (name, r) in sets {
                    let k = self.konst(Word::str(name));
                    self.emit(Inst::BuildPush { b, src: k });
                    self.emit(Inst::BuildPush { b, src: r });
                }
                self.finish(b, Build::Records)
            }
            Expr::Field(record, name) => {
                let r = self.expr(record, env, cx)?;
                let k = self.konst(Word::str(name));
                self.op2(Op2::Apply, r, k)
            }
            Expr::Except(base, updates, at) => {
                let base = self.expr(base, env, cx)?;
                let mut value = self.op1(Op1::Normalize, base);
                for update in updates {
                    let mut keys = Vec::with_capacity(update.path.len());
                    for key in &update.path {
                        keys.push(match key {
                            ExceptKey::Index(e) => {
                                let k = self.expr(e, env, cx)?;
                                self.op1(Op1::Normalize, k)
                            }
                            ExceptKey::Field(name) => self.konst(Word::str(name)),
                        });
                    }
                    value = self.update_path(value, &keys, &update.value, *at, env, cx)?;
                }
                value
            }
            Expr::Times(sets) => {
                let mut regs = Vec::with_capacity(sets.len());
                for set in sets {
                    regs.push(self.expr(set, env, cx)?);
                }
                let b = self.builder();
                self.emit(Inst::BuildStart { b });
                for r in regs {
                    self.emit(Inst::BuildPush { b, src: r });
                }
                self.finish(b, Build::Product)
            }
            Expr::Unchanged(inner) => self.unchanged(inner, env, cx)?,
            Expr::Enabled(_) => self.leaf(e, env, cx),
            Expr::BoxAction(a, v) => self.any_res(|c, t| {
                let a = c.expr(a, env, cx)?;
                c.test(a, true, t);
                let u = c.unchanged(v, env, cx)?;
                c.test(u, true, t);
                Ok(())
            })?,
            Expr::AngleAction(a, v) => self.all_res(|c, f| {
                let a = c.expr(a, env, cx)?;
                c.test(a, false, f);
                let u = c.unchanged(v, env, cx)?;
                c.test(u, true, f);
                Ok(())
            })?,
            Expr::Temporal(..) => self.fail("a temporal formula can't be evaluated on states"),
        })
    }

    fn finish(&mut self, b: u32, kind: Build) -> Reg {
        let dst = self.reg();
        self.emit(Inst::BuildFinish { b, dst, kind });
        dst
    }

    fn tuple(&mut self, regs: &[Reg]) -> Reg {
        let b = self.builder();
        self.emit(Inst::BuildStart { b });
        for r in regs {
            self.emit(Inst::BuildPush { b, src: *r });
        }
        self.finish(b, Build::Seq)
    }

    /// A boolean that is `TRUE` unless `body` jumps to the label it is given.
    fn all_res(&mut self, body: impl FnOnce(&mut Self, Label) -> CResult<()>) -> CResult<Reg> {
        let (res, f, end) = (self.reg(), self.label(), self.label());
        body(self, f)?;
        self.set_to(res, Word::TRUE);
        self.jump(end);
        self.place(f);
        self.set_to(res, Word::FALSE);
        self.place(end);
        Ok(res)
    }

    /// A boolean that is `FALSE` unless `body` jumps to the label it is given.
    fn any_res(&mut self, body: impl FnOnce(&mut Self, Label) -> CResult<()>) -> CResult<Reg> {
        let (res, t, end) = (self.reg(), self.label(), self.label());
        body(self, t)?;
        self.set_to(res, Word::FALSE);
        self.jump(end);
        self.place(t);
        self.set_to(res, Word::TRUE);
        self.place(end);
        Ok(res)
    }

    /// Loops over a set's elements; `body` gets each element and the label after the loop.
    fn each(
        &mut self,
        set: Reg,
        order: Order,
        mut body: impl FnMut(&mut Self, Reg, Label) -> CResult<()>,
    ) -> CResult<()> {
        let it = self.iter();
        self.emit(Inst::IterStart { it, set, order });
        let (head, done) = (self.label(), self.label());
        self.place(head);
        let x = self.reg();
        self.emit(Inst::IterNext { it, dst: x, done });
        body(self, x, done)?;
        self.jump(head);
        self.place(done);
        Ok(())
    }

    /// Loops over each combination of the sets' elements, in order, binding the binders.
    fn nested(
        &mut self,
        binders: &'static [Binder],
        sets: &[Reg],
        env: &CEnv,
        chosen: &mut Vec<Reg>,
        body: NestedBody<'_, 'm, 'h, 's>,
    ) -> CResult<()> {
        let Some((binder, rest)) = binders.split_first() else {
            return body(self, env, chosen);
        };
        self.each(sets[0], Order::Forward, |c, x, _| {
            let env = c.bind_pattern(env, &binder.pattern, x);
            chosen.push(x);
            c.nested(rest, &sets[1..], &env, chosen, body)?;
            chosen.pop();
            Ok(())
        })
    }

    fn bind_pattern(&mut self, env: &CEnv, pattern: &Pattern, x: Reg) -> CEnv {
        match pattern {
            Pattern::Name(id) => env.push(*id, Bind::Reg(x)),
            Pattern::Tuple(ids) => {
                let n = ids.len() as u32;
                let dst = self.regs(n);
                let template = self.message(format!("can't bind {n} names to {{}}"));
                self.emit(Inst::Destructure { src: x, dst, n, template });
                let mut env = env.clone();
                for (i, id) in ids.iter().enumerate() {
                    env = env.push(*id, Bind::Reg(dst + i as u32));
                }
                env
            }
        }
    }

    /// A binder's set, enumerated (`Interp::binder_set`).
    fn binder_set(&mut self, binder: &'static Binder, env: &CEnv, cx: Cxs) -> CResult<Reg> {
        Ok(match &binder.set {
            Some(set) => {
                let s = self.expr(set, env, cx)?;
                self.op1(Op1::Elems, s)
            }
            None => self.fail("a bound variable without a set can't be enumerated"),
        })
    }

    /// Every binder's set, in order, before anything is bound.
    fn binder_sets(
        &mut self,
        binders: &'static [Binder],
        env: &CEnv,
        cx: Cxs,
    ) -> CResult<Vec<Reg>> {
        binders.iter().map(|b| self.binder_set(b, env, cx)).collect()
    }

    fn quantifier(
        &mut self,
        binders: &'static [Binder],
        body: &'static Expr,
        env: &CEnv,
        cx: Cxs,
        forall: bool,
    ) -> CResult<Reg> {
        let sets = self.binder_sets(binders, env, cx)?;
        let (res, out, end) = (self.reg(), self.label(), self.label());
        self.nested(binders, &sets, env, &mut Vec::new(), &mut |c, env, _| {
            let b = c.expr(body, env, cx)?;
            c.test(b, !forall, out);
            Ok(())
        })?;
        self.set_to(res, Word::bool(forall));
        self.jump(end);
        self.place(out);
        self.set_to(res, Word::bool(!forall));
        self.place(end);
        Ok(res)
    }

    /// The function `[binders |-> body]` (`Interp::materialize`).
    fn materialize(
        &mut self,
        binders: &'static [Binder],
        body: &'static Expr,
        env: &CEnv,
        cx: Cxs,
    ) -> CResult<Reg> {
        let sets = self.binder_sets(binders, env, cx)?;
        let b = self.builder();
        self.emit(Inst::BuildStart { b });
        let single = binders.len() == 1;
        self.nested(binders, &sets, env, &mut Vec::new(), &mut |c, env, chosen| {
            let key = if single { chosen[0] } else { c.tuple(chosen) };
            let v = c.expr(body, env, cx)?;
            let v = c.op1(Op1::Normalize, v);
            c.emit(Inst::BuildPush { b, src: key });
            c.emit(Inst::BuildPush { b, src: v });
            Ok(())
        })?;
        Ok(self.finish(b, Build::Function))
    }

    /// Binds a function definition's bound variables to an argument in its domain
    /// (`Interp::bind_fn_arg`).
    fn bind_fn_arg(
        &mut self,
        binders: &'static [Binder],
        env: &CEnv,
        x: Reg,
        what: &str,
        cx: Cxs,
    ) -> CResult<CEnv> {
        let template = self.message(format!("{{}} is not in the domain of {what}"));
        let parts: Vec<Reg> = if binders.len() == 1 {
            vec![x]
        } else {
            let n = binders.len() as u32;
            let dst = self.regs(n);
            self.emit(Inst::Destructure { src: x, dst, n, template });
            (0..n).map(|i| dst + i).collect()
        };
        let mut bound = env.clone();
        for (binder, part) in binders.iter().zip(parts) {
            if let Some(set) = &binder.set {
                let s = self.expr(set, env, cx)?;
                let m = self.op2(Op2::In, part, s);
                let ok = self.label();
                self.test(m, true, ok);
                self.emit(Inst::FailWith { template, value: x });
                self.place(ok);
            }
            bound = self.bind_pattern(&bound, &binder.pattern, part);
        }
        Ok(bound)
    }

    fn update_path(
        &mut self,
        value: Reg,
        keys: &[Reg],
        new: &'static Expr,
        at: LocalId,
        env: &CEnv,
        cx: Cxs,
    ) -> CResult<Reg> {
        let (key, rest) = keys.split_first().expect("an EXCEPT path has a key");
        let (res, missing, end) = (self.reg(), self.label(), self.label());
        self.op1(Op1::RequireFunction, value);
        let d = self.op2(Op2::InDomain, value, *key);
        self.test(d, false, missing);
        let old = self.op2(Op2::Apply, value, *key);
        let updated = if rest.is_empty() {
            let env = env.push(at, Bind::Reg(old));
            let n = self.expr(new, &env, cx)?;
            self.op1(Op1::Normalize, n)
        } else {
            self.update_path(old, rest, new, at, env, cx)?
        };
        let r = self.op3(Op3::Except, value, *key, updated);
        self.mov(res, r);
        self.jump(end);
        self.place(missing);
        self.mov(res, value);
        self.place(end);
        Ok(res)
    }

    /// Whether `e` has the same value in the next state as in this one.
    fn unchanged(&mut self, e: &'static Expr, env: &CEnv, cx: Cxs) -> CResult<Reg> {
        let Some(primed) = cx.primed() else {
            return Ok(self.fail("UNCHANGED where there is no next state"));
        };
        let a = self.expr(e, env, cx)?;
        let b = self.expr(e, env, primed)?;
        Ok(self.op2(Op2::Eq, a, b))
    }

    fn local(&mut self, id: LocalId, env: &CEnv, cx: Cxs) -> CResult<Reg> {
        Ok(match env.get(id).cloned() {
            Some(Bind::Reg(r)) => r,
            Some(Bind::Const(w)) => self.konst(w),
            Some(Bind::Thunk(t)) => self.force(&t, cx)?,
            Some(Bind::Op(_)) => self.fail("an operator where a value was expected"),
            Some(Bind::FnDef(f)) => {
                let env = f.env.push(f.self_id, Bind::FnDef(f.clone()));
                self.materialize(f.binders, f.body, &env, cx)?
            }
            None => self.fail("internal error: an unbound local"),
        })
    }

    /// A thunk's value where it is used. It is remembered while the states it reads can't
    /// change, as the interpreter's `force_thunk` remembers it.
    fn force(&mut self, t: &Rc<CThunk>, cx: Cxs) -> CResult<Reg> {
        let cheap =
            matches!(t.expr, Expr::Value(_) | Expr::Var(_) | Expr::PrimedVar(_) | Expr::Local(_));
        if cheap || !self.remembered(t, cx) {
            return self.expr(t.expr, &t.env, cx);
        }
        let slot = t.slots + u32::from(cx.primed);
        let (dst, hit) = (self.reg(), self.label());
        self.emit(Inst::CacheGet { slot, dst, hit });
        let r = self.expr(t.expr, &t.env, cx)?;
        self.emit(Inst::CacheSet { slot, src: r });
        self.mov(dst, r);
        self.place(hit);
        Ok(dst)
    }

    /// Whether a thunk's value is kept in its cache slot where `cx` forces it, as the
    /// interpreter remembers a thunk's: always in checks, never in initial states, and while
    /// successors are found only outside a prime, for a thunk that doesn't read the next state.
    fn remembered(&mut self, t: &CThunk, cx: Cxs) -> bool {
        match cx.run {
            Run::Check => true,
            Run::Next => !cx.primed && !self.thunk_reads_next(t),
            Run::Init => false,
        }
    }

    fn thunk_reads_next(&mut self, t: &CThunk) -> bool {
        if let Some(reads) = self.reads_next.get(&t.id) {
            return *reads;
        }
        // Assume it doesn't while it's looked into, which a cycle can't make wrong: a
        // thunk's value doesn't depend on itself.
        self.reads_next.insert(t.id, false);
        let reads = self.expr_reads_next(t.expr, &t.env);
        self.reads_next.insert(t.id, reads);
        reads
    }

    /// Whether evaluating `e` may read the next state.
    fn expr_reads_next(&mut self, e: &Expr, env: &CEnv) -> bool {
        match e {
            Expr::PrimedVar(_)
            | Expr::Prime(_)
            | Expr::Unchanged(_)
            | Expr::BoxAction(..)
            | Expr::AngleAction(..)
            | Expr::Temporal(..) => true,
            Expr::Enabled(_) => false,
            Expr::Call(op, _) | Expr::ApplyFnDef(op, ..) | Expr::OpArg(OpRef::User { op, .. })
                if self.interp.is_action(*op) =>
            {
                true
            }
            Expr::Local(id) | Expr::OpArg(OpRef::Local(id)) => match env.get(*id).cloned() {
                Some(bind) => self.bind_reads_next(&bind),
                None => false,
            },
            Expr::CallLocal(id, args) => {
                let op = env.get(*id).cloned();
                op.is_some_and(|b| self.bind_reads_next(&b))
                    || args.iter().any(|a| self.expr_reads_next(a, env))
            }
            _ => any_child(e, &mut |child| self.expr_reads_next(child, env)),
        }
    }

    fn bind_reads_next(&mut self, bind: &Bind) -> bool {
        match bind {
            Bind::Reg(_) | Bind::Const(_) => false,
            Bind::Thunk(t) => self.thunk_reads_next(t),
            Bind::Op(op) => match &**op {
                COp::User { op, leading } => {
                    self.interp.is_action(*op) || leading.iter().any(|b| self.bind_reads_next(b))
                }
                COp::Builtin(_) => false,
                COp::Closure { body, env, .. } => self.expr_reads_next(body, env),
            },
            Bind::FnDef(f) => {
                self.expr_reads_next(f.body, &f.env)
                    || f.binders
                        .iter()
                        .any(|b| b.set.as_ref().is_some_and(|s| self.expr_reads_next(s, &f.env)))
            }
        }
    }

    /// A constant definition's value, computed once by the interpreter, as TLC computes it
    /// before checking.
    fn fold(&mut self, op: OpId) -> Result<Word, String> {
        if let Some(folded) = self.folded.get(&op) {
            return folded.clone();
        }
        let folded = match self.interp.call(op, &[], &Env::default(), Cx::CONSTANT) {
            Ok(v) => to_word(self.heap, &v).map_err(|e| e.to_string()),
            Err(err) => Err(err.to_string()),
        };
        self.folded.insert(op, folded.clone());
        folded
    }

    /// Whether `e` is a constant wherever it is: it reads no state, and refers to no local,
    /// not even one it binds itself, which keeps the check simple and conservative.
    fn closed_constant(&self, e: &Expr) -> bool {
        match e {
            Expr::Var(_)
            | Expr::PrimedVar(_)
            | Expr::Prime(_)
            | Expr::Unchanged(_)
            | Expr::Enabled(_)
            | Expr::BoxAction(..)
            | Expr::AngleAction(..)
            | Expr::Temporal(..)
            | Expr::Local(_)
            | Expr::CallLocal(..)
            | Expr::OpArg(OpRef::Local(_)) => false,
            Expr::Call(op, _) | Expr::ApplyFnDef(op, ..) | Expr::OpArg(OpRef::User { op, .. })
                if !self.interp.is_constant(*op) =>
            {
                false
            }
            _ => !any_child(e, &mut |child| !self.closed_constant(child)),
        }
    }

    /// The value of the constant set `e`, computed by the interpreter once.
    fn fold_set(&mut self, e: &'static Expr) -> Result<Word, String> {
        let at = std::ptr::from_ref(e).addr();
        if let Some(folded) = self.folded_sets.get(&at) {
            return folded.clone();
        }
        let folded = match self.interp.eval(e, &Env::default(), Cx::CONSTANT) {
            Ok(v) => to_word(self.heap, &v).map_err(|e| e.to_string()),
            Err(err) => Err(err.to_string()),
        };
        self.folded_sets.insert(at, folded.clone());
        folded
    }

    fn folded(&mut self, op: OpId) -> Reg {
        match self.fold(op) {
            Ok(w) => self.konst(w),
            Err(m) => self.fail(m),
        }
    }

    fn call(
        &mut self,
        op: OpId,
        args: &'static [Expr],
        env: &CEnv,
        cx: Cxs,
        e: &'static Expr,
    ) -> CResult<Reg> {
        if !args.is_empty() {
            if self.stack.contains(&op) {
                return Ok(self.leaf(e, env, cx));
            }
            let callee = self.callee_env(op, args, env, true);
            return self.eval_def(op, &callee, cx);
        }
        if self.interp.is_constant(op) {
            return Ok(self.folded(op));
        }
        if self.stack.contains(&op) {
            return Ok(self.leaf(e, env, cx));
        }
        let remembered = match cx.run {
            Run::Check => true,
            Run::Next => !cx.primed && !self.interp.is_action(op),
            Run::Init => false,
        };
        if !remembered {
            return self.eval_def(op, &CEnv::default(), cx);
        }
        let slot = match self.globals.get(&(op, cx.primed)) {
            Some(slot) => *slot,
            None => {
                let slot = self.code.slots;
                self.code.slots += 1;
                self.globals.insert((op, cx.primed), slot);
                slot
            }
        };
        let (dst, hit) = (self.reg(), self.label());
        self.emit(Inst::CacheGet { slot, dst, hit });
        let r = self.eval_def(op, &CEnv::default(), cx)?;
        self.emit(Inst::CacheSet { slot, src: r });
        self.mov(dst, r);
        self.place(hit);
        Ok(dst)
    }

    fn eval_def(&mut self, op: OpId, callee: &CEnv, cx: Cxs) -> CResult<Reg> {
        let def = &self.interp.program.ops[op];
        self.stack.push(op);
        let r = match &def.kind {
            OpKind::Operator => self.expr(&def.body, callee, cx),
            OpKind::Function(spec) => self.materialize(&spec.binders, &def.body, callee, cx),
            OpKind::Unused => Ok(self.fail(format!("internal error: {} was not loaded", def.name))),
        };
        self.stack.pop();
        r
    }

    fn call_op(
        &mut self,
        op: &Rc<COp>,
        args: &'static [Expr],
        env: &CEnv,
        cx: Cxs,
        e: &'static Expr,
    ) -> CResult<Reg> {
        match &**op {
            COp::Builtin(b) => self.builtin(*b, args, env, cx, e),
            COp::User { op: id, leading } => {
                if self.stack.contains(id) {
                    return Ok(self.leaf(e, env, cx));
                }
                let def = &self.interp.program.ops[*id];
                let mut callee = CEnv::default();
                for (p, b) in def.params.iter().zip(leading) {
                    callee = callee.push(p.id, b.clone());
                }
                let rest = &def.params[leading.len().min(def.params.len())..];
                let callee = self.bind_params(callee, rest, args, env, true);
                self.eval_def(*id, &callee, cx)
            }
            COp::Closure { params, body, env: defined, self_id } => {
                let key = CLOSURE | (*body as *const Expr as usize);
                if self.stack.contains(&key) {
                    return Ok(self.leaf(e, env, cx));
                }
                let mut callee = defined.clone();
                if let Some(id) = self_id {
                    callee = callee.push(*id, Bind::Op(op.clone()));
                }
                let callee = self.bind_params(callee, params, args, env, true);
                self.stack.push(key);
                let r = self.expr(body, &callee, cx);
                self.stack.pop();
                r
            }
        }
    }

    /// An operator value applied to values that are already bound, as `SelectSeq`'s test.
    fn apply_op(&mut self, op: &Rc<COp>, args: &[Reg], cx: Cxs) -> CResult<Reg> {
        match &**op {
            COp::Builtin(b) => Ok(self.apply_builtin(*b, args)),
            COp::User { op: id, leading } => {
                if self.stack.contains(id) {
                    return unsupported("a recursive operator passed to SelectSeq");
                }
                let def = &self.interp.program.ops[*id];
                let mut callee = CEnv::default();
                let binds = leading.iter().cloned().chain(args.iter().map(|r| Bind::Reg(*r)));
                for (p, b) in def.params.iter().zip(binds) {
                    callee = callee.push(p.id, b);
                }
                self.eval_def(*id, &callee, cx)
            }
            COp::Closure { params, body, env, self_id } => {
                let key = CLOSURE | (*body as *const Expr as usize);
                if self.stack.contains(&key) {
                    return unsupported("a recursive operator passed to SelectSeq");
                }
                let mut callee = env.clone();
                if let Some(id) = self_id {
                    callee = callee.push(*id, Bind::Op(op.clone()));
                }
                for (p, r) in params.iter().zip(args) {
                    callee = callee.push(p.id, Bind::Reg(*r));
                }
                self.stack.push(key);
                let r = self.expr(body, &callee, cx);
                self.stack.pop();
                r
            }
        }
    }

    fn apply_fn_def(
        &mut self,
        op: OpId,
        leading: &'static [Expr],
        arg: &'static Expr,
        env: &CEnv,
        cx: Cxs,
        e: &'static Expr,
    ) -> CResult<Reg> {
        let x = self.expr(arg, env, cx)?;
        let x = self.op1(Op1::Normalize, x);
        if self.interp.is_constant(op)
            && let Ok(f) = self.fold(op)
        {
            let f = self.konst(f);
            return Ok(self.op2(Op2::Apply, f, x));
        }
        let def = &self.interp.program.ops[op];
        let OpKind::Function(FnSpec { binders, .. }) = &def.kind else {
            return Ok(
                self.fail(format!("internal error: {} is not a function definition", def.name))
            );
        };
        if self.stack.contains(&op) {
            return Ok(self.leaf(e, env, cx));
        }
        let callee = self.callee_env(op, leading, env, true);
        let callee = self.bind_fn_arg(binders, &callee, x, def.name, cx)?;
        self.stack.push(op);
        let r = self.expr(&def.body, &callee, cx);
        self.stack.pop();
        r
    }

    fn fn_apply(
        &mut self,
        f: &'static Expr,
        arg: &'static Expr,
        env: &CEnv,
        cx: Cxs,
        e: &'static Expr,
    ) -> CResult<Reg> {
        if let Expr::Local(id) = f
            && let Some(Bind::FnDef(fc)) = env.get(*id).cloned()
        {
            let key = CLOSURE | (fc.body as *const Expr as usize);
            if fc.recursive || self.stack.contains(&key) {
                return Ok(self.leaf(e, env, cx));
            }
            let x = self.expr(arg, env, cx)?;
            let x = self.op1(Op1::Normalize, x);
            let callee = fc.env.push(fc.self_id, Bind::FnDef(fc.clone()));
            let callee = self.bind_fn_arg(fc.binders, &callee, x, "a LET function", cx)?;
            self.stack.push(key);
            let r = self.expr(fc.body, &callee, cx);
            self.stack.pop();
            return r;
        }
        if let Expr::FnCons(binders, body) = f {
            let x = self.expr(arg, env, cx)?;
            let x = self.op1(Op1::Normalize, x);
            let callee = self.bind_fn_arg(binders, env, x, "a function", cx)?;
            return self.expr(body, &callee, cx);
        }
        let f = self.expr(f, env, cx)?;
        let x = self.expr(arg, env, cx)?;
        Ok(self.op2(Op2::Apply, f, x))
    }

    fn builtin(
        &mut self,
        b: Builtin,
        args: &'static [Expr],
        env: &CEnv,
        cx: Cxs,
        e: &'static Expr,
    ) -> CResult<Reg> {
        Ok(match b {
            Builtin::Implies => {
                let (res, t, end) = (self.reg(), self.label(), self.label());
                let a = self.expr(&args[0], env, cx)?;
                self.test(a, false, t);
                let b = self.expr(&args[1], env, cx)?;
                self.test(b, true, t);
                self.set_to(res, Word::FALSE);
                self.jump(end);
                self.place(t);
                self.set_to(res, Word::TRUE);
                self.place(end);
                res
            }
            Builtin::In | Builtin::NotIn => {
                let x = self.expr(&args[0], env, cx)?;
                let x = self.op1(Op1::Normalize, x);
                let m = self.member(x, &args[1], env, cx)?;
                if b == Builtin::In { m } else { self.op1(Op1::Not, m) }
            }
            Builtin::Subseteq => {
                let s = self.expr(&args[0], env, cx)?;
                let s = self.op1(Op1::Elems, s);
                self.all_res(|c, f| {
                    c.each(s, Order::Forward, |c, x, _| {
                        let m = c.member(x, &args[1], env, cx)?;
                        c.test(m, false, f);
                        Ok(())
                    })
                })?
            }
            Builtin::SelectSeq => {
                let s = self.expr(&args[0], env, cx)?;
                let op = match &args[1] {
                    Expr::OpArg(r) => self.op_ref(r, env),
                    Expr::Local(id) => match env.get(*id) {
                        Some(Bind::Op(op)) => Ok(op.clone()),
                        _ => Err("expected an operator as an argument".to_string()),
                    },
                    _ => Err("expected an operator as an argument".to_string()),
                };
                let op = match op {
                    Ok(op) => op,
                    Err(m) => return Ok(self.fail(m)),
                };
                self.op1(Op1::Len, s);
                let b = self.builder();
                self.emit(Inst::BuildStart { b });
                self.each(s, Order::Forward, |c, x, _| {
                    let keep = c.apply_op(&op, &[x], cx)?;
                    let skip = c.label();
                    c.test(keep, false, skip);
                    c.emit(Inst::BuildPush { b, src: x });
                    c.place(skip);
                    Ok(())
                })?;
                self.finish(b, Build::Seq)
            }
            Builtin::SortSeq | Builtin::JavaTime => self.leaf(e, env, cx),
            _ => {
                let mut regs = Vec::with_capacity(args.len());
                for arg in args {
                    regs.push(self.expr(arg, env, cx)?);
                }
                self.apply_builtin(b, &regs)
            }
        })
    }

    /// A built-in applied to values (`Interp::apply_builtin`).
    fn apply_builtin(&mut self, b: Builtin, a: &[Reg]) -> Reg {
        use Builtin::*;
        let arith = |op| Op2::Arith(op);
        match b {
            Not => self.op1(Op1::Not, a[0]),
            Implies => {
                let (res, t, end) = (self.reg(), self.label(), self.label());
                self.test(a[0], false, t);
                self.test(a[1], true, t);
                self.set_to(res, Word::FALSE);
                self.jump(end);
                self.place(t);
                self.set_to(res, Word::TRUE);
                self.place(end);
                res
            }
            Equiv => self.op2(Op2::Equiv, a[0], a[1]),
            Eq => self.op2(Op2::Eq, a[0], a[1]),
            Neq => self.op2(Op2::Neq, a[0], a[1]),
            In => self.op2(Op2::In, a[0], a[1]),
            NotIn => {
                let m = self.op2(Op2::In, a[0], a[1]);
                self.op1(Op1::Not, m)
            }
            Subseteq => self.op2(Op2::Subseteq, a[0], a[1]),
            Supseteq => self.op2(Op2::Subseteq, a[1], a[0]),
            ProperSubset | ProperSupset => {
                let (x, y) = if b == ProperSubset { (a[0], a[1]) } else { (a[1], a[0]) };
                let (res, f, end) = (self.reg(), self.label(), self.label());
                let s = self.op2(Op2::Subseteq, x, y);
                self.test(s, false, f);
                let eq = self.op2(Op2::Eq, a[0], a[1]);
                self.test(eq, true, f);
                self.set_to(res, Word::TRUE);
                self.jump(end);
                self.place(f);
                self.set_to(res, Word::FALSE);
                self.place(end);
                res
            }
            Cup => self.op2(Op2::Set(SetOp::Cup), a[0], a[1]),
            Cap => self.op2(Op2::Set(SetOp::Cap), a[0], a[1]),
            SetMinus => self.op2(Op2::Set(SetOp::Minus), a[0], a[1]),
            Powerset => self.op1(Op1::Powerset, a[0]),
            BigUnion => self.op1(Op1::BigUnion, a[0]),
            Domain => self.op1(Op1::Domain, a[0]),
            Boolean => {
                let w = self.heap.boolean();
                self.konst(w)
            }
            StringSet => {
                let w = self.heap.lazy(crate::store::Kind::Strings, &[]);
                self.konst(w)
            }
            Plus => self.op2(arith(Arith::Plus), a[0], a[1]),
            Minus => self.op2(arith(Arith::Minus), a[0], a[1]),
            Times => self.op2(arith(Arith::Times), a[0], a[1]),
            Exp => self.op2(arith(Arith::Exp), a[0], a[1]),
            Div => self.op2(arith(Arith::Div), a[0], a[1]),
            Mod => self.op2(arith(Arith::Mod), a[0], a[1]),
            Neg => self.op1(Op1::Neg, a[0]),
            Lt => self.op2(Op2::Lt, a[0], a[1]),
            Gt => self.op2(Op2::Gt, a[0], a[1]),
            Le => self.op2(Op2::Le, a[0], a[1]),
            Ge => self.op2(Op2::Ge, a[0], a[1]),
            Range => self.op2(Op2::Range, a[0], a[1]),
            Nat => {
                let w = self.heap.lazy(crate::store::Kind::Nat, &[]);
                self.konst(w)
            }
            Int => {
                let w = self.heap.lazy(crate::store::Kind::Int, &[]);
                self.konst(w)
            }
            Seq => self.op1(Op1::Seqs, a[0]),
            Len => self.op1(Op1::Len, a[0]),
            Concat => self.op2(Op2::Concat, a[0], a[1]),
            Append => self.op2(Op2::Append, a[0], a[1]),
            Head => self.op1(Op1::Head, a[0]),
            Tail => self.op1(Op1::Tail, a[0]),
            SubSeq => self.op3(Op3::SubSeq, a[0], a[1], a[2]),
            SelectSeq | SortSeq => {
                self.fail("an operator that takes an operator can't be applied to values")
            }
            IsFiniteSet => self.op1(Op1::IsFiniteSet, a[0]),
            Cardinality => self.op1(Op1::Cardinality, a[0]),
            Print => self.op2(Op2::Print, a[0], a[1]),
            PrintT => self.op1(Op1::PrintT, a[0]),
            Assert => self.op2(Op2::Assert, a[0], a[1]),
            JavaTime => {
                let none = self.konst(Word::FALSE);
                self.op1(Op1::JavaTime, none)
            }
            SingletonFn => self.op2(Op2::SingletonFn, a[0], a[1]),
            MergeFn => self.op2(Op2::MergeFn, a[0], a[1]),
            Permutations => self.op1(Op1::Permutations, a[0]),
            RandomElement => self.op1(Op1::RandomElement, a[0]),
            ToString => self.op1(Op1::ToString, a[0]),
            TLCEval => a[0],
        }
    }

    /// Whether `x` is in the set `set` denotes, without enumerating the set where its
    /// expression says how to test membership (`Interp::member`).
    fn member(&mut self, x: Reg, set: &'static Expr, env: &CEnv, cx: Cxs) -> CResult<Reg> {
        // A set the interpreter keeps lazy, built from constants only, is folded once: TypeOK's
        // `network \in [Proc -> [Proc -> Seq(Message)]]` is then one membership test, which
        // the runtime decides as the interpreter's `member` does, without loops of bytecode.
        let lazy = matches!(
            set,
            Expr::FnSet(..)
                | Expr::RecordSet(_)
                | Expr::Times(_)
                | Expr::Builtin(Builtin::Seq | Builtin::Powerset, _)
        );
        if lazy
            && self.closed_constant(set)
            && let Ok(w) = self.fold_set(set)
        {
            let s = self.konst(w);
            return Ok(self.op2(Op2::In, x, s));
        }
        match set {
            Expr::SetFilter(binder, pred) => {
                let Some(base) = &binder.set else {
                    return Ok(self.fail("a set filter needs a bound set"));
                };
                self.all_res(|c, f| {
                    let m = c.member(x, base, env, cx)?;
                    c.test(m, false, f);
                    let env = c.bind_pattern(env, &binder.pattern, x);
                    let p = c.expr(pred, &env, cx)?;
                    c.test(p, false, f);
                    Ok(())
                })
            }
            Expr::Builtin(Builtin::SetMinus, args) => self.all_res(|c, f| {
                let m = c.member(x, &args[0], env, cx)?;
                c.test(m, false, f);
                let m = c.member(x, &args[1], env, cx)?;
                c.test(m, true, f);
                Ok(())
            }),
            Expr::Builtin(Builtin::Cap, args) => self.all_res(|c, f| {
                for arg in args.iter() {
                    let m = c.member(x, arg, env, cx)?;
                    c.test(m, false, f);
                }
                Ok(())
            }),
            Expr::Builtin(Builtin::Cup, args) => self.any_res(|c, t| {
                for arg in args.iter() {
                    let m = c.member(x, arg, env, cx)?;
                    c.test(m, true, t);
                }
                Ok(())
            }),
            Expr::Builtin(Builtin::BigUnion, args) => {
                if let Expr::SetEnum(sets) = &args[0] {
                    return self.any_res(|c, t| {
                        for s in sets {
                            let m = c.member(x, s, env, cx)?;
                            c.test(m, true, t);
                        }
                        Ok(())
                    });
                }
                let sets = self.expr(&args[0], env, cx)?;
                let sets = self.op1(Op1::Elems, sets);
                self.any_res(|c, t| {
                    c.each(sets, Order::Forward, |c, s, _| {
                        let m = c.op2(Op2::In, x, s);
                        c.test(m, true, t);
                        Ok(())
                    })
                })
            }
            Expr::Builtin(Builtin::Powerset, args) => self.all_res(|c, f| {
                let is_set = c.op1(Op1::IsSet, x);
                c.test(is_set, false, f);
                let elements = c.op1(Op1::Elems, x);
                c.each(elements, Order::Forward, |c, e, _| {
                    let m = c.member(e, &args[0], env, cx)?;
                    c.test(m, false, f);
                    Ok(())
                })
            }),
            Expr::Builtin(Builtin::Seq, args) => self.all_res(|c, f| {
                let len = c.op1(Op1::TupleLen, x);
                let none = c.konst(Word::int(-1));
                let not_tuple = c.op2(Op2::Eq, len, none);
                c.test(not_tuple, true, f);
                c.each(x, Order::Forward, |c, e, _| {
                    let m = c.member(e, &args[0], env, cx)?;
                    c.test(m, false, f);
                    Ok(())
                })
            }),
            Expr::FnSet(domain, range) => self.all_res(|c, f| {
                let is_fn = c.op1(Op1::IsFunction, x);
                c.test(is_fn, false, f);
                let d = c.op1(Op1::Domain, x);
                let expected = c.expr(domain, env, cx)?;
                let same = c.op2(Op2::Eq, d, expected);
                c.test(same, false, f);
                c.each(x, Order::Values, |c, v, _| {
                    let m = c.member(v, range, env, cx)?;
                    c.test(m, false, f);
                    Ok(())
                })
            }),
            Expr::RecordSet(fields) => self.all_res(|c, f| {
                let len = c.op1(Op1::RecordLen, x);
                let n = c.konst(Word::int(fields.len() as i32));
                let same = c.op2(Op2::Eq, len, n);
                c.test(same, false, f);
                for (name, field_set) in fields {
                    let k = c.konst(Word::str(name));
                    let has = c.op2(Op2::InDomain, x, k);
                    c.test(has, false, f);
                    let v = c.op2(Op2::Apply, x, k);
                    let m = c.member(v, field_set, env, cx)?;
                    c.test(m, false, f);
                }
                Ok(())
            }),
            Expr::Times(sets) => self.all_res(|c, f| {
                let len = c.op1(Op1::TupleLen, x);
                let n = c.konst(Word::int(sets.len() as i32));
                let same = c.op2(Op2::Eq, len, n);
                c.test(same, false, f);
                for (i, s) in sets.iter().enumerate() {
                    let k = c.konst(Word::int(i as i32 + 1));
                    let v = c.op2(Op2::Apply, x, k);
                    let m = c.member(v, s, env, cx)?;
                    c.test(m, false, f);
                }
                Ok(())
            }),
            Expr::Call(op, args)
                if matches!(self.interp.program.ops[*op].kind, OpKind::Operator) =>
            {
                // A constant is computed once; one that can't be enumerated is unfolded.
                if args.is_empty()
                    && self.interp.is_constant(*op)
                    && let Ok(w) = self.fold(*op)
                {
                    let s = self.konst(w);
                    return Ok(self.op2(Op2::In, x, s));
                }
                if self.stack.contains(op) {
                    return unsupported("membership in a recursive set definition");
                }
                let callee = self.callee_env(*op, args, env, true);
                self.stack.push(*op);
                let r = self.member(x, &self.interp.program.ops[*op].body, &callee, cx);
                self.stack.pop();
                r
            }
            Expr::Local(id) => match env.get(*id).cloned() {
                Some(Bind::Thunk(t)) => self.member(x, t.expr, &t.env, cx),
                _ => {
                    let s = self.expr(set, env, cx)?;
                    Ok(self.op2(Op2::In, x, s))
                }
            },
            Expr::Let(defs, body) => {
                let env = self.bind_let(defs, env, true);
                self.member(x, body, &env, cx)
            }
            _ => {
                let s = self.expr(set, env, cx)?;
                Ok(self.op2(Op2::In, x, s))
            }
        }
    }

    /// The interpreter evaluates `e` here, with the compiled bindings.
    fn leaf(&mut self, e: &'static Expr, env: &CEnv, cx: Cxs) -> Reg {
        // The interpreter takes a thunk's value from its cache slot when the compiled code
        // computed it already: GameOfLife's and Sailfish's recursive operators get arguments
        // computed once per state, not once per call. A leaf that reads the next state may
        // force a thunk inside a prime, where the slot's value doesn't hold, so it gets none.
        let cached = (!self.expr_reads_next(e, env)).then_some(cx);
        let locals = self.recipes(env, cached);
        let dst = self.reg();
        let leaf = self.code.leaves.len() as u32;
        self.code.leaves.push(Leaf { expr: e, locals, cur: cx.cur, next: cx.next });
        self.emit(Inst::Leaf { leaf, dst });
        dst
    }

    /// How a leaf binds the locals of `env`. With `cached`, the context the leaf runs in,
    /// a thunk the compiled code caches there is taken from its slot when it is filled.
    fn recipes(&mut self, env: &CEnv, cached: Option<Cxs>) -> Arc<[(LocalId, Recipe)]> {
        let mut out: Vec<(LocalId, Recipe)> =
            env.bindings().into_iter().map(|(id, b)| (id, self.recipe(b, cached))).collect();
        out.reverse();
        out.into()
    }

    fn recipe(&mut self, bind: &Bind, cached: Option<Cxs>) -> Recipe {
        match bind {
            Bind::Reg(r) => Recipe::Reg(*r),
            Bind::Const(w) => Recipe::Const(*w),
            Bind::Thunk(t) => Recipe::Thunk {
                expr: t.expr,
                env: self.recipes(&t.env, cached),
                cached: match cached {
                    Some(cx) if self.remembered(t, cx) => Some(t.slots + u32::from(cx.primed)),
                    _ => None,
                },
            },
            Bind::Op(op) => match &**op {
                COp::User { op, leading } => {
                    Recipe::User(*op, leading.iter().map(|b| self.recipe(b, cached)).collect())
                }
                COp::Builtin(b) => Recipe::Builtin(*b),
                COp::Closure { params, body, env, self_id } => Recipe::Closure {
                    params,
                    body,
                    self_id: *self_id,
                    env: self.recipes(env, cached),
                },
            },
            Bind::FnDef(f) => Recipe::FnDef {
                binders: f.binders,
                recursive: f.recursive,
                body: f.body,
                self_id: f.self_id,
                env: self.recipes(&f.env, cached),
            },
        }
    }

    // Walks.

    fn cons(&mut self, act: CAct, next: Acts) -> Acts {
        let id = self.id();
        Some(Rc::new(ActNode { id, act, next }))
    }

    /// Walks `e` with the conjuncts in `k` still to do and the variables `s` assigned
    /// (`Enumerator::states`). The code falls through when the walk is done.
    fn walk(&mut self, e: &'static Expr, env: &CEnv, k: &K, s: u64) -> CResult<()> {
        self.budget()?;
        let cx = self.walk_cx(s);
        match e {
            Expr::And(items) => {
                let Some((first, rest)) = items.split_first() else {
                    return self.proceed(k, s);
                };
                let mut acts = k.acts.clone();
                for item in rest.iter().rev() {
                    acts = self.cons(CAct::Pred(item, env.clone()), acts);
                }
                self.walk(first, env, &K { acts, term: k.term }, s)
            }
            Expr::Or(items) => {
                for item in items {
                    self.walk(item, env, k, s)?;
                }
                Ok(())
            }
            Expr::Exists(binders, body) => {
                let sets = self.binder_sets(binders, env, cx)?;
                self.nested(binders, &sets, env, &mut Vec::new(), &mut |c, env, _| {
                    c.walk(body, env, k, s)
                })
            }
            Expr::Forall(binders, body) => self.walk_forall(binders, body, env, k, s),
            Expr::If(cond, then, other) => {
                let c = self.expr(cond, env, cx)?;
                let (f, end) = (self.label(), self.label());
                self.test(c, false, f);
                self.walk(then, env, k, s)?;
                self.jump(end);
                self.place(f);
                self.walk(other, env, k, s)?;
                self.place(end);
                Ok(())
            }
            Expr::Case(arms, other) => {
                let end = self.label();
                for (guard, body) in arms {
                    let next = self.label();
                    let g = self.expr(guard, env, cx)?;
                    self.test(g, false, next);
                    self.walk(body, env, k, s)?;
                    self.jump(end);
                    self.place(next);
                }
                match other {
                    Some(other) => self.walk(other, env, k, s)?,
                    None => {
                        self.fail("no CASE arm applies");
                    }
                }
                self.place(end);
                Ok(())
            }
            Expr::Let(defs, body) => {
                let env = self.bind_let(defs, env, true);
                self.walk(body, &env, k, s)
            }
            Expr::Call(op, args) => {
                let def = &self.interp.program.ops[*op];
                // TLC evaluates constant definitions once, before checking, so it doesn't walk them.
                if !matches!(def.kind, OpKind::Operator)
                    || (args.is_empty() && self.interp.is_constant(*op))
                {
                    return self.guard(e, env, k, s);
                }
                if self.stack.contains(op) {
                    return unsupported(format!(
                        "{}, a recursive operator walked as an action",
                        def.name
                    ));
                }
                let callee = self.callee_env(*op, args, env, true);
                self.stack.push(*op);
                let r = self.walk(&def.body, &callee, k, s);
                self.stack.pop();
                r
            }
            Expr::CallLocal(id, args) => {
                let Some(Bind::Op(op)) = env.get(*id).cloned() else {
                    self.fail("internal error: a local operator that isn't one");
                    return Ok(());
                };
                match self.op_action(&op, args, env, true) {
                    Some((callee, body, key)) => {
                        if self.stack.contains(&key) {
                            return unsupported("a recursive operator walked as an action");
                        }
                        self.stack.push(key);
                        let r = self.walk(body, &callee, k, s);
                        self.stack.pop();
                        r
                    }
                    None => self.guard(e, env, k, s),
                }
            }
            Expr::Local(id) => match env.get(*id).cloned() {
                Some(Bind::Thunk(t)) => self.walk(t.expr, &t.env, k, s),
                _ => self.guard(e, env, k, s),
            },
            Expr::Builtin(Builtin::Implies, args) => {
                let a = self.expr(&args[0], env, cx)?;
                let (f, end) = (self.label(), self.label());
                self.test(a, false, f);
                self.walk(&args[1], env, k, s)?;
                self.jump(end);
                self.place(f);
                self.proceed(k, s)?;
                self.place(end);
                Ok(())
            }
            Expr::Builtin(Builtin::Eq, args) => match self.target(&args[0], env) {
                Some(i) => {
                    let v = self.expr(&args[1], env, cx)?;
                    let v = self.op1(Op1::Normalize, v);
                    if s & bit(i) == 0 {
                        self.emit(Inst::StoreNext { var: i as u32, src: v });
                        self.proceed(k, s | bit(i))
                    } else {
                        let old = self.read(Src::Next(s), i, true);
                        let same = self.op2(Op2::Eq, old, v);
                        let skip = self.label();
                        self.test(same, false, skip);
                        self.proceed(k, s)?;
                        self.place(skip);
                        Ok(())
                    }
                }
                None => self.guard(e, env, k, s),
            },
            Expr::Builtin(b @ (Builtin::In | Builtin::Subseteq), args) => {
                match self.target(&args[0], env) {
                    Some(i) if s & bit(i) == 0 => {
                        let set = self.expr(&args[1], env, cx)?;
                        let set = if *b == Builtin::Subseteq {
                            self.op1(Op1::Powerset, set)
                        } else {
                            set
                        };
                        let set = self.op1(Op1::Elems, set);
                        self.each(set, Order::Forward, |c, x, _| {
                            c.emit(Inst::StoreNext { var: i as u32, src: x });
                            c.proceed(k, s | bit(i))
                        })
                    }
                    // An assigned variable makes it a guard.
                    _ => self.guard(e, env, k, s),
                }
            }
            Expr::Unchanged(inner) if self.mode == Mode::Next => {
                self.walk_unchanged(inner, env, k, s)
            }
            Expr::BoxAction(a, v) if self.mode == Mode::Next => {
                self.walk(a, env, k, s)?;
                self.walk_unchanged(v, env, k, s)
            }
            Expr::AngleAction(a, v) if self.mode == Mode::Next => {
                let acts = self.cons(CAct::Changed(v, env.clone()), k.acts.clone());
                self.walk(a, env, &K { acts, term: k.term }, s)
            }
            Expr::FnApply(f, arg) => {
                let lambda = self.lambda(f, env, self.mode == Mode::Next)?;
                self.walk_lambda(lambda, arg, env, k, s, e)
            }
            Expr::ApplyFnDef(op, leading, arg) => {
                let lambda = self.fn_def_lambda(*op, leading, env, self.mode == Mode::Next, true);
                self.walk_lambda(lambda, arg, env, k, s, e)
            }
            Expr::Value(Value::Bool(true)) => self.proceed(k, s),
            Expr::Value(Value::Bool(false)) => Ok(()),
            _ => self.guard(e, env, k, s),
        }
    }

    fn guard(&mut self, e: &'static Expr, env: &CEnv, k: &K, s: u64) -> CResult<()> {
        let cx = self.walk_cx(s);
        let r = self.expr(e, env, cx)?;
        let skip = self.label();
        self.test(r, false, skip);
        self.proceed(k, s)?;
        self.place(skip);
        Ok(())
    }

    /// The variable `e` assigns: `x` in an initial state, `x'` in a step.
    fn target(&self, e: &'static Expr, env: &CEnv) -> Option<usize> {
        match (self.mode, e) {
            (Mode::Init, _) => var_of(e, env),
            (Mode::Next, Expr::PrimedVar(i)) => Some(*i),
            (Mode::Next, Expr::Prime(inner)) => var_of(inner, env),
            (Mode::Next, Expr::Local(id)) => match env.get(*id) {
                Some(Bind::Thunk(t)) => self.target(t.expr, &t.env),
                _ => None,
            },
            _ => None,
        }
    }

    /// The parts of `UNCHANGED e`: variables, through tuples and definitions, and expressions.
    fn unchanged_items(
        &mut self,
        e: &'static Expr,
        env: &CEnv,
        items: &mut Vec<UItem>,
        emit: bool,
    ) -> CResult<()> {
        match e {
            Expr::Var(i) => items.push(UItem::Var(*i)),
            Expr::Tuple(parts) => {
                for part in parts {
                    self.unchanged_items(part, env, items, emit)?;
                }
            }
            Expr::Call(op, args)
                if matches!(self.interp.program.ops[*op].kind, OpKind::Operator) =>
            {
                if self.stack.contains(op) {
                    return unsupported("UNCHANGED of a recursive operator");
                }
                let callee = self.callee_env(*op, args, env, emit);
                self.stack.push(*op);
                let r =
                    self.unchanged_items(&self.interp.program.ops[*op].body, &callee, items, emit);
                self.stack.pop();
                r?;
            }
            Expr::Local(id) => match env.get(*id).cloned() {
                Some(Bind::Thunk(t)) => self.unchanged_items(t.expr, &t.env, items, emit)?,
                _ => items.push(UItem::Expr(e, env.clone())),
            },
            _ => items.push(UItem::Expr(e, env.clone())),
        }
        Ok(())
    }

    /// `UNCHANGED e`: assigns each unassigned variable in `e` its current value, and checks
    /// the rest, in order.
    fn walk_unchanged(&mut self, e: &'static Expr, env: &CEnv, k: &K, s: u64) -> CResult<()> {
        let mut items = Vec::new();
        self.unchanged_items(e, env, &mut items, true)?;
        let fail = self.label();
        let mut s = s;
        for item in items {
            match item {
                UItem::Var(i) if s & bit(i) == 0 => {
                    let v = self.read(Src::Cur, i, false);
                    self.emit(Inst::StoreNext { var: i as u32, src: v });
                    s |= bit(i);
                }
                UItem::Var(i) => {
                    let next = self.read(Src::Next(s), i, true);
                    let cur = self.read(Src::Cur, i, false);
                    let same = self.op2(Op2::Eq, next, cur);
                    self.test(same, false, fail);
                }
                UItem::Expr(e, env) => {
                    let cx = self.walk_cx(s);
                    let same = self.unchanged(e, &env, cx)?;
                    self.test(same, false, fail);
                }
            }
        }
        self.proceed(k, s)?;
        self.place(fail);
        Ok(())
    }

    /// The function `f` is, if TLC walks into it when it applies it
    /// (`Enumerator::lambda`).
    fn lambda(&mut self, f: &'static Expr, env: &CEnv, keep_lazy: bool) -> CResult<Lambda> {
        Ok(match f {
            Expr::FnCons(binders, body) => {
                let l = CLambda { binders, body, env: env.clone(), recursive: false };
                unless_built(l, keep_lazy)
            }
            Expr::Call(op, args) => {
                let def = &self.interp.program.ops[*op];
                match &def.kind {
                    OpKind::Function(_) => self.fn_def_lambda(*op, args, env, keep_lazy, true),
                    OpKind::Operator if self.interp.is_constant(*op) => {
                        if self.stack.contains(op) {
                            return unsupported("a recursive function definition");
                        }
                        self.stack.push(*op);
                        let r = self.lambda(&def.body, &CEnv::default(), false);
                        self.stack.pop();
                        r?
                    }
                    OpKind::Operator => {
                        if self.stack.contains(op) {
                            return unsupported("a recursive function definition");
                        }
                        let callee = self.callee_env(*op, args, env, true);
                        self.stack.push(*op);
                        let r = self.lambda(&def.body, &callee, keep_lazy);
                        self.stack.pop();
                        r?
                    }
                    OpKind::Unused => Lambda::Guard,
                }
            }
            Expr::CallLocal(id, args) => match env.get(*id).cloned() {
                Some(Bind::Op(op)) => match self.op_action(&op, args, env, true) {
                    Some((callee, body, key)) => {
                        if self.stack.contains(&key) {
                            return unsupported("a recursive function definition");
                        }
                        self.stack.push(key);
                        let r = self.lambda(body, &callee, keep_lazy);
                        self.stack.pop();
                        r?
                    }
                    None => Lambda::Guard,
                },
                _ => Lambda::Guard,
            },
            Expr::Let(defs, body) => {
                let env = self.bind_let(defs, env, true);
                self.lambda(body, &env, keep_lazy)?
            }
            Expr::Local(id) => match env.get(*id).cloned() {
                Some(Bind::FnDef(fc)) => {
                    let l = CLambda {
                        binders: fc.binders,
                        body: fc.body,
                        env: fc.env.push(fc.self_id, Bind::FnDef(fc.clone())),
                        recursive: fc.recursive,
                    };
                    unless_built(l, keep_lazy)
                }
                Some(Bind::Thunk(t)) => self.lambda(t.expr, &t.env, keep_lazy)?,
                _ => Lambda::Guard,
            },
            _ => Lambda::Guard,
        })
    }

    fn fn_def_lambda(
        &mut self,
        op: OpId,
        leading: &'static [Expr],
        env: &CEnv,
        keep_lazy: bool,
        emit: bool,
    ) -> Lambda {
        let def = &self.interp.program.ops[op];
        let OpKind::Function(spec) = &def.kind else {
            return Lambda::Guard;
        };
        let l = CLambda {
            binders: &spec.binders,
            body: &def.body,
            env: self.callee_env(op, leading, env, emit),
            recursive: spec.recursive,
        };
        unless_built(l, keep_lazy && !self.interp.is_constant(op))
    }

    fn walk_lambda(
        &mut self,
        lambda: Lambda,
        arg: &'static Expr,
        env: &CEnv,
        k: &K,
        s: u64,
        e: &'static Expr,
    ) -> CResult<()> {
        match lambda {
            Lambda::Guard => self.guard(e, env, k, s),
            Lambda::Walk(l) => self.apply_lambda(&l, arg, env, k, s),
            Lambda::Dynamic(l) => {
                let cx = self.walk_cx(s);
                let (walk, end) = (self.label(), self.label());
                for binder in l.binders {
                    match &binder.set {
                        None => {
                            self.jump(walk);
                            break;
                        }
                        Some(set) => {
                            let r = self.expr(set, &l.env, cx)?;
                            let enumerated = self.op1(Op1::IsEnumerated, r);
                            self.test(enumerated, false, walk);
                        }
                    }
                }
                self.guard(e, env, k, s)?;
                self.jump(end);
                self.place(walk);
                self.apply_lambda(&l, arg, env, k, s)?;
                self.place(end);
                Ok(())
            }
        }
    }

    /// Walks the body of `lambda` at `arg` as part of the predicate.
    fn apply_lambda(
        &mut self,
        l: &CLambda,
        arg: &'static Expr,
        env: &CEnv,
        k: &K,
        s: u64,
    ) -> CResult<()> {
        let cx = self.walk_cx(s);
        let x = self.expr(arg, env, cx)?;
        let x = self.op1(Op1::Normalize, x);
        let callee = self.bind_fn_arg(l.binders, &l.env, x, "a function", cx)?;
        let key = CLOSURE | (l.body as *const Expr as usize);
        if self.stack.contains(&key) {
            return unsupported("a recursive function walked as an action");
        }
        self.stack.push(key);
        let r = self.walk(l.body, &callee, k, s);
        self.stack.pop();
        r
    }

    /// `\A` in an action: walks the body for the first binding, then the last back to the
    /// second, each with the next binding still to do. A body that holds at most once,
    /// without assigning, is a loop; any other is unrolled.
    fn walk_forall(
        &mut self,
        binders: &'static [Binder],
        body: &'static Expr,
        env: &CEnv,
        k: &K,
        s: u64,
    ) -> CResult<()> {
        let mark = self.to_clear.len();
        let guard_like = self.guard_like(body, env, s, 0);
        self.to_clear.truncate(mark);
        if !guard_like {
            return self.walk_forall_unrolled(binders, body, env, k, s);
        }
        let cx = self.walk_cx(s);
        let sets = self.binder_sets(binders, env, cx)?;
        let set = match sets.as_slice() {
            [set] => *set,
            sets => {
                let b = self.builder();
                self.emit(Inst::BuildStart { b });
                for r in sets {
                    self.emit(Inst::BuildPush { b, src: *r });
                }
                let product = self.finish(b, Build::Product);
                self.op1(Op1::Elems, product)
            }
        };
        let bind = |c: &mut Self, x: Reg| c.bind_binders(binders, env, x);
        let it = self.iter();
        self.emit(Inst::IterStart { it, set, order: Order::Walk });
        let (rest, passed, fail) = (self.label(), self.label(), self.label());
        let first = self.reg();
        self.emit(Inst::IterNext { it, dst: first, done: passed });
        let bound = bind(self, first);
        self.walk(body, &bound, &K { acts: None, term: Term::Guard { yes: rest, no: fail } }, s)?;
        self.jump(fail);
        self.place(rest);
        let x = self.reg();
        self.emit(Inst::IterNext { it, dst: x, done: passed });
        let bound = bind(self, x);
        if s == self.all {
            // Every variable is assigned: the rest of the conjuncts is one guard.
            let holds = self.expr(body, &bound, cx)?;
            self.test(holds, false, fail);
            self.jump(rest);
        } else {
            self.walk(
                body,
                &bound,
                &K { acts: None, term: Term::Guard { yes: rest, no: fail } },
                s,
            )?;
            self.jump(fail);
        }
        self.place(passed);
        self.proceed(k, s)?;
        self.place(fail);
        Ok(())
    }

    /// `\A` over a body that may hold more than once, or assign: the bindings become
    /// conjuncts, as in the interpreter, in code compiled for each number of bindings.
    fn walk_forall_unrolled(
        &mut self,
        binders: &'static [Binder],
        body: &'static Expr,
        env: &CEnv,
        k: &K,
        s: u64,
    ) -> CResult<()> {
        let cx = self.walk_cx(s);
        let sets = self.binder_sets(binders, env, cx)?;
        let set = match sets.as_slice() {
            [set] => *set,
            sets => {
                let b = self.builder();
                self.emit(Inst::BuildStart { b });
                for r in sets {
                    self.emit(Inst::BuildPush { b, src: *r });
                }
                let product = self.finish(b, Build::Product);
                self.op1(Op1::Elems, product)
            }
        };
        let n = self.op1(Op1::Cardinality, set);
        let end = self.label();
        let sizes: Vec<Label> = (0..=MAX_UNROLLED).map(|_| self.label()).collect();
        for (size, label) in sizes.iter().enumerate() {
            let size = self.konst(Word::int(size as i32));
            let same = self.op2(Op2::Eq, n, size);
            self.test(same, true, *label);
        }
        self.fail(UNROLLED);
        for (size, label) in sizes.into_iter().enumerate() {
            self.place(label);
            if size == 0 {
                self.proceed(k, s)?;
                self.jump(end);
                continue;
            }
            // Every binding first, in order, as `for_each_binding` binds them.
            let mut envs = Vec::with_capacity(size);
            for i in 0..size {
                let index = self.konst(Word::int(i as i32));
                let x = self.op2(Op2::ElemAt, set, index);
                envs.push(self.bind_binders(binders, env, x));
            }
            // The first binding, then the last back to the second.
            let mut acts = k.acts.clone();
            for bound in &envs[1..] {
                acts = self.cons(CAct::Pred(body, bound.clone()), acts);
            }
            self.walk(body, &envs[0], &K { acts, term: k.term }, s)?;
            self.jump(end);
        }
        self.place(end);
        Ok(())
    }

    /// Binds the binders to `x`: the element, or with several binders the tuple of them.
    fn bind_binders(&mut self, binders: &'static [Binder], env: &CEnv, x: Reg) -> CEnv {
        if let [binder] = binders {
            return self.bind_pattern(env, &binder.pattern, x);
        }
        let n = binders.len() as u32;
        let dst = self.regs(n);
        let template = self.message(format!("can't bind {n} names to {{}}"));
        self.emit(Inst::Destructure { src: x, dst, n, template });
        let mut bound = env.clone();
        for (i, binder) in binders.iter().enumerate() {
            bound = self.bind_pattern(&bound, &binder.pattern, dst + i as u32);
        }
        bound
    }

    /// Whether walking `e` is a guard: it holds at most once and assigns nothing.
    fn guard_like(&mut self, e: &'static Expr, env: &CEnv, s: u64, depth: u32) -> bool {
        if depth > 64 {
            return false;
        }
        let d = depth + 1;
        match e {
            Expr::And(items) => items.iter().all(|i| self.guard_like(i, env, s, d)),
            Expr::Or(items) => {
                items.len() <= 1 && items.iter().all(|i| self.guard_like(i, env, s, d))
            }
            Expr::Exists(..) => false,
            Expr::Forall(_, body) => self.guard_like(body, env, s, d),
            Expr::If(_, t, f) => self.guard_like(t, env, s, d) && self.guard_like(f, env, s, d),
            Expr::Case(arms, other) => {
                arms.iter().all(|(_, b)| self.guard_like(b, env, s, d))
                    && other.as_ref().is_none_or(|o| self.guard_like(o, env, s, d))
            }
            Expr::Let(defs, body) => {
                let env = self.bind_let(defs, env, false);
                self.guard_like(body, &env, s, d)
            }
            Expr::Call(op, args) => {
                let def = &self.interp.program.ops[*op];
                if !matches!(def.kind, OpKind::Operator)
                    || (args.is_empty() && self.interp.is_constant(*op))
                {
                    return true;
                }
                if self.stack.contains(op) {
                    return false;
                }
                let callee = self.callee_env(*op, args, env, false);
                self.stack.push(*op);
                let r = self.guard_like(&def.body, &callee, s, d);
                self.stack.pop();
                r
            }
            Expr::CallLocal(id, args) => match env.get(*id).cloned() {
                Some(Bind::Op(op)) => match self.op_action(&op, args, env, false) {
                    Some((callee, body, key)) => {
                        if self.stack.contains(&key) {
                            return false;
                        }
                        self.stack.push(key);
                        let r = self.guard_like(body, &callee, s, d);
                        self.stack.pop();
                        r
                    }
                    None => true,
                },
                _ => true,
            },
            Expr::Local(id) => match env.get(*id).cloned() {
                Some(Bind::Thunk(t)) => self.guard_like(t.expr, &t.env, s, d),
                _ => true,
            },
            Expr::Builtin(Builtin::Implies, args) => self.guard_like(&args[1], env, s, d),
            Expr::Builtin(Builtin::Eq, args) => match self.target(&args[0], env) {
                Some(i) => s & bit(i) != 0,
                None => true,
            },
            Expr::Builtin(Builtin::In | Builtin::Subseteq, args) => {
                match self.target(&args[0], env) {
                    Some(i) => s & bit(i) != 0,
                    None => true,
                }
            }
            Expr::Unchanged(inner) if self.mode == Mode::Next => {
                let mut items = Vec::new();
                self.unchanged_items(inner, env, &mut items, false).is_ok()
                    && items.iter().all(|item| match item {
                        UItem::Var(i) => s & bit(*i) != 0,
                        UItem::Expr(..) => true,
                    })
            }
            Expr::BoxAction(..) if self.mode == Mode::Next => false,
            Expr::AngleAction(a, _) if self.mode == Mode::Next => self.guard_like(a, env, s, d),
            Expr::FnApply(f, _) => match self.lambda_body(f, env, d) {
                None => true,
                Some(None) => false,
                Some(Some((body, env))) => self.guard_like(body, &env, s, d),
            },
            Expr::ApplyFnDef(op, ..) => {
                let def = &self.interp.program.ops[*op];
                !self.stack.contains(op) && {
                    self.stack.push(*op);
                    let r = self.guard_like(&def.body, &CEnv::default(), s, d);
                    self.stack.pop();
                    r
                }
            }
            _ => true,
        }
    }

    /// For analysis: `None` if applying `f` is certainly a guard, `Some(None)` if it can't
    /// be told, and the body TLC may walk otherwise.
    #[allow(clippy::type_complexity)]
    fn lambda_body(
        &mut self,
        f: &'static Expr,
        env: &CEnv,
        depth: u32,
    ) -> Option<Option<(&'static Expr, CEnv)>> {
        if depth > 64 {
            return Some(None);
        }
        match f {
            Expr::FnCons(_, body) => Some(Some((body, env.clone()))),
            Expr::Call(op, args) => {
                let def = &self.interp.program.ops[*op];
                match &def.kind {
                    OpKind::Function(_) => Some(Some((&def.body, CEnv::default()))),
                    OpKind::Operator => {
                        if self.stack.contains(op) {
                            return Some(None);
                        }
                        let callee = self.callee_env(*op, args, env, false);
                        self.stack.push(*op);
                        let r = self.lambda_body(&def.body, &callee, depth + 1);
                        self.stack.pop();
                        r
                    }
                    OpKind::Unused => None,
                }
            }
            Expr::CallLocal(..) => Some(None),
            Expr::Let(defs, body) => {
                let env = self.bind_let(defs, env, false);
                self.lambda_body(body, &env, depth + 1)
            }
            Expr::Local(id) => match env.get(*id).cloned() {
                Some(Bind::FnDef(fc)) => {
                    Some(Some((fc.body, fc.env.push(fc.self_id, Bind::FnDef(fc.clone())))))
                }
                Some(Bind::Thunk(t)) => self.lambda_body(t.expr, &t.env, depth + 1),
                _ => None,
            },
            _ => None,
        }
    }

    /// Goes on with the rest of the walk (`Enumerator::proceed`).
    fn proceed(&mut self, k: &K, s: u64) -> CResult<()> {
        match (k.term, &k.acts) {
            (Term::Emit, None) => self.emit_state(s),
            (Term::Guard { yes, .. }, None) => self.jump(yes),
            (term, Some(node)) => {
                let key = (node.id, s, term);
                let label = match self.conts.get(&key) {
                    Some(label) => *label,
                    None => {
                        let label = self.label();
                        self.conts.insert(key, label);
                        self.pending.push((label, k.clone(), s));
                        label
                    }
                };
                match term {
                    Term::Emit => self.emit(Inst::Call { to: label }),
                    Term::Guard { .. } => self.jump(label),
                }
            }
        }
        Ok(())
    }

    /// The code `proceed` calls, for a list of conjuncts that isn't empty.
    fn proceed_body(&mut self, k: &K, s: u64) -> CResult<()> {
        let node = k.acts.as_ref().expect("conjuncts to proceed with");
        if s == self.all {
            return self.all_assigned(k, s);
        }
        let rest = K { acts: node.next.clone(), term: k.term };
        match &node.act {
            CAct::Pred(e, env) => self.walk(e, env, &rest, s),
            CAct::Changed(v, env) => {
                let cx = self.walk_cx(s);
                let same = self.unchanged(v, env, cx)?;
                let skip = self.label();
                self.test(same, true, skip);
                self.proceed(&rest, s)?;
                self.place(skip);
                Ok(())
            }
        }
    }

    /// Every variable is assigned: what is left is one guard.
    fn all_assigned(&mut self, k: &K, s: u64) -> CResult<()> {
        let fail = self.label();
        let cx = self.walk_cx(s);
        let mut acts = k.acts.clone();
        while let Some(node) = acts {
            match &node.act {
                CAct::Pred(e, env) => {
                    let holds = self.expr(e, env, cx)?;
                    self.test(holds, false, fail);
                }
                CAct::Changed(v, env) => {
                    let same = self.unchanged(v, env, cx)?;
                    self.test(same, true, fail);
                }
            }
            acts = node.next.clone();
        }
        match k.term {
            Term::Emit => self.emit_state(s),
            Term::Guard { yes, .. } => self.jump(yes),
        }
        self.place(fail);
        Ok(())
    }

    fn emit_state(&mut self, s: u64) {
        match self.mode {
            Mode::Init if s == self.all => {
                let mask = self.mask(0);
                self.emit(Inst::Emit { mask });
            }
            Mode::Init => {
                let var =
                    (0..self.vars).find(|v| s & bit(*v) == 0).expect("an unassigned variable");
                let name = self.interp.program.vars[var];
                self.fail(format!("the initial predicate doesn't assign {name} a value"));
            }
            Mode::Next => {
                let mask = self.mask(!s & self.all);
                self.emit(Inst::Emit { mask });
            }
        }
    }
}

/// `lambda`, unless TLC built it where it evaluated its definition: it builds a function
/// unless it keeps functions lazy, the function is recursive, or a domain isn't an
/// enumerated set or an interval (`Enumerator::unless_built`).
fn unless_built(l: CLambda, keep_lazy: bool) -> Lambda {
    if keep_lazy || l.recursive { Lambda::Walk(l) } else { Lambda::Dynamic(l) }
}

/// The variable `e` is, through parameters bound to it.
fn var_of(e: &'static Expr, env: &CEnv) -> Option<usize> {
    match e {
        Expr::Var(i) => Some(*i),
        Expr::Local(id) => match env.get(*id) {
            Some(Bind::Thunk(t)) => var_of(t.expr, &t.env),
            _ => None,
        },
        _ => None,
    }
}
