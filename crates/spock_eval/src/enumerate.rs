//! Initial states and successors: the states a predicate allows, found TLC's way.
//!
//! A predicate is walked conjunct by conjunct, left to right, with the conjuncts still to do
//! in a list (TLC's `ActionItemList`). `x = e` assigns an unassigned variable and compares an
//! assigned one; `x \in S` and `x \subseteq S` branch over the values; `\/`, `\E`, `IF` and
//! `CASE` branch or choose; an operator's body is walked in place, and so is the body of a
//! function TLC hasn't built when it applies it (`Lambda`). Anything else is a guard.
//! Once every variable is assigned, the rest is evaluated as one guard, so a later `\/` no
//! longer branches: TLC does this (`Tool.getNextStatesAllAssigned`), and it decides how many
//! states are generated.
//!
//! A step that leaves a variable unassigned keeps its value: spock's implicit `UNCHANGED`
//! (RFD0001). TLC rejects such steps, so the two agree on every spec TLC checks.

use std::rc::Rc;

use crate::{
    env::{Cx, Env, Slot, StateRef, StatesKey},
    error::{EvalError, Result},
    eval::{Bound, Interp},
    ir::*,
    value::{LazySet, Value},
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Init,
    Next,
}

enum Act {
    Pred(&'static Expr, Env),
    /// `<<A>>_v`'s `v' # v`, checked once `A` is.
    Changed(&'static Expr, Env),
}

struct ActsNode {
    act: Act,
    next: Acts,
}

type Acts = Option<Rc<ActsNode>>;

fn cons(act: Act, next: Acts) -> Acts {
    Some(Rc::new(ActsNode { act, next }))
}

/// What a state receives: whether to keep enumerating.
pub type Sink<'o> = &'o mut dyn FnMut(Vec<Value>) -> Result<bool>;

/// Enumerates the initial states the conjuncts allow, in TLC's order. Returns `false` if
/// `out` stopped it.
pub fn initial_states(interp: &Interp, init: &[(&'static Expr, Env)], out: Sink) -> Result<bool> {
    let vars = interp.program.vars.len();
    let mut e = Enumerator {
        interp,
        mode: Mode::Init,
        cur: &[],
        cur_key: None,
        building: vec![None; vars],
        assigned: 0,
        out,
    };
    let mut acts = None;
    for (expr, env) in init.iter().rev() {
        acts = cons(Act::Pred(expr, env.clone()), acts);
    }
    e.proceed(&acts)
}

/// Enumerates the successors of `cur` under the action, in TLC's order. Returns `false` if
/// `out` stopped it.
pub fn successors(
    interp: &Interp,
    next: &'static Expr,
    env: &Env,
    cur: &[Value],
    out: Sink,
) -> Result<bool> {
    let vars = interp.program.vars.len();
    let mut e = Enumerator {
        interp,
        mode: Mode::Next,
        cur,
        cur_key: Some(StatesKey::fresh()),
        building: vec![None; vars],
        assigned: 0,
        out,
    };
    e.states(next, env, &None)
}

struct Enumerator<'a, 'o> {
    interp: &'a Interp,
    mode: Mode,
    cur: &'a [Value],
    /// Names `cur` for memos while its successors are found.
    cur_key: Option<StatesKey>,
    building: Vec<Option<Value>>,
    assigned: usize,
    out: Sink<'o>,
}

/// A function that TLC hasn't built when a predicate applies it: a `FcnLambdaValue` without
/// its `fcnRcd`. TLC walks its body as part of the predicate (`Tool.getNextStates` and
/// `getInitStates`, `OPCODE_fa`), so each way the body holds is a state, where it tests a
/// built function's value once.
struct Lambda {
    binders: &'static [Binder],
    body: &'static Expr,
    env: Env,
    recursive: bool,
}

enum Unchanged {
    Var(usize),
    Expr(&'static Expr, Env),
}

impl Enumerator<'_, '_> {
    fn cx(&self) -> Cx<'_> {
        match self.mode {
            Mode::Init => Cx::building(StateRef::Partial(&self.building), StateRef::None, None),
            Mode::Next => Cx::building(
                StateRef::Full(self.cur),
                StateRef::Partial(&self.building),
                self.cur_key,
            ),
        }
    }

    fn states(&mut self, e: &'static Expr, env: &Env, acts: &Acts) -> Result<bool> {
        let interp = self.interp;
        match e {
            Expr::And(items) => {
                let Some((first, rest)) = items.split_first() else {
                    return self.proceed(acts);
                };
                let mut acts = acts.clone();
                for item in rest.iter().rev() {
                    acts = cons(Act::Pred(item, env.clone()), acts);
                }
                self.states(first, env, &acts)
            }
            Expr::Or(items) => {
                for item in items {
                    if !self.states(item, env, acts)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Expr::Exists(binders, body) => {
                let mut sets = Vec::with_capacity(binders.len());
                for binder in binders {
                    sets.push(interp.binder_set(binder, env, self.cx())?);
                }
                self.exists(binders, &sets, body, env, acts)
            }
            Expr::Forall(binders, body) => {
                let mut envs = Vec::new();
                interp.for_each_binding(binders, env, self.cx(), &mut |env| {
                    envs.push(env.clone());
                    Ok(true)
                })?;
                let Some((first, rest)) = envs.split_first() else {
                    return self.proceed(acts);
                };
                // TLC's order: the first binding, then the last back to the second.
                let mut acts = acts.clone();
                for env in rest {
                    acts = cons(Act::Pred(body, env.clone()), acts);
                }
                self.states(body, first, &acts)
            }
            Expr::If(c, t, f) => {
                let branch = if interp.eval_bool(c, env, self.cx())? { t } else { f };
                self.states(branch, env, acts)
            }
            Expr::Case(arms, other) => {
                for (guard, body) in arms {
                    if interp.eval_bool(guard, env, self.cx())? {
                        return self.states(body, env, acts);
                    }
                }
                match other {
                    Some(other) => self.states(other, env, acts),
                    None => Err(EvalError::new("no CASE arm applies")),
                }
            }
            Expr::Let(defs, body) => self.states(body, &interp.bind_let(defs, env), acts),
            Expr::Call(op, args) => {
                let def = &interp.program.ops[*op];
                // TLC evaluates constant definitions once, before checking, so it doesn't walk them.
                if !matches!(def.kind, OpKind::Operator)
                    || (args.is_empty() && interp.is_constant(*op))
                {
                    return self.guard(e, env, acts);
                }
                let callee = interp.callee_env(*op, args, env)?;
                self.states(&def.body, &callee, acts).map_err(|err| err.context(def.name))
            }
            Expr::CallLocal(id, args) => {
                let Some(Slot::Op(op)) = env.get(*id) else {
                    return Err(EvalError::new("internal error: a local operator that isn't one"));
                };
                match interp.op_val_action(&op.clone(), args, env)? {
                    Some((callee, body)) => self.states(body, &callee, acts),
                    None => self.guard(e, env, acts),
                }
            }
            Expr::Local(id) => match env.get(*id) {
                Some(Slot::Thunk(t)) => {
                    let t = t.clone();
                    self.states(t.expr, &t.env, acts)
                }
                _ => self.guard(e, env, acts),
            },
            Expr::Builtin(Builtin::Implies, args) => {
                if interp.eval_bool(&args[0], env, self.cx())? {
                    self.states(&args[1], env, acts)
                } else {
                    self.proceed(acts)
                }
            }
            Expr::Builtin(Builtin::Eq, args) => match self.target(&args[0], env) {
                Some(i) => {
                    let value = interp.eval(&args[1], env, self.cx())?.normalize()?;
                    match &self.building[i] {
                        None => self.assign(i, value, acts),
                        Some(old) if *old == value => self.proceed(acts),
                        Some(_) => Ok(true),
                    }
                }
                None => self.guard(e, env, acts),
            },
            Expr::Builtin(b @ (Builtin::In | Builtin::Subseteq), args) => {
                match self.target(&args[0], env) {
                    Some(i) if self.building[i].is_none() => {
                        let mut set = interp.eval(&args[1], env, self.cx())?;
                        if *b == Builtin::Subseteq {
                            set = Value::lazy(LazySet::Subset(set));
                        }
                        for x in set.elements()?.iter() {
                            if !self.assign(i, x.clone(), acts)? {
                                return Ok(false);
                            }
                        }
                        Ok(true)
                    }
                    // An assigned variable makes it a guard.
                    _ => self.guard(e, env, acts),
                }
            }
            Expr::Unchanged(inner) if self.mode == Mode::Next => self.unchanged(inner, env, acts),
            Expr::BoxAction(a, v) if self.mode == Mode::Next => {
                if !self.states(a, env, acts)? {
                    return Ok(false);
                }
                self.unchanged(v, env, acts)
            }
            Expr::AngleAction(a, v) if self.mode == Mode::Next => {
                let acts = cons(Act::Changed(v, env.clone()), acts.clone());
                self.states(a, env, &acts)
            }
            Expr::FnApply(f, arg) => match self.lambda(f, env, self.mode == Mode::Next)? {
                Some(lambda) => self.apply_lambda(&lambda, arg, env, acts),
                None => self.guard(e, env, acts),
            },
            Expr::ApplyFnDef(op, leading, arg) => {
                match self.fn_def_lambda(*op, leading, env, self.mode == Mode::Next)? {
                    Some(lambda) => self.apply_lambda(&lambda, arg, env, acts),
                    None => self.guard(e, env, acts),
                }
            }
            Expr::Value(Value::Bool(true)) => self.proceed(acts),
            Expr::Value(Value::Bool(false)) => Ok(true),
            _ => self.guard(e, env, acts),
        }
    }

    /// The function `f` is, if TLC hasn't built it when it applies it. A step keeps
    /// functions lazy (`EvalControl.KeepLazy`); initial states and constant definitions,
    /// which TLC computes once before checking, build the ones they can.
    fn lambda(&self, f: &'static Expr, env: &Env, keep_lazy: bool) -> Result<Option<Lambda>> {
        let interp = self.interp;
        match f {
            Expr::FnCons(binders, body) => {
                let lambda = Lambda { binders, body, env: env.clone(), recursive: false };
                self.unless_built(lambda, keep_lazy)
            }
            Expr::Call(op, args) => {
                let def = &interp.program.ops[*op];
                match &def.kind {
                    OpKind::Function(_) => self.fn_def_lambda(*op, args, env, keep_lazy),
                    OpKind::Operator if interp.is_constant(*op) => {
                        self.lambda(&def.body, &Env::default(), false)
                    }
                    OpKind::Operator => {
                        let callee = interp.callee_env(*op, args, env)?;
                        self.lambda(&def.body, &callee, keep_lazy)
                    }
                    OpKind::Unused => Ok(None),
                }
            }
            Expr::CallLocal(id, args) => {
                let Some(Slot::Op(op)) = env.get(*id) else {
                    return Ok(None);
                };
                match interp.op_val_action(&op.clone(), args, env)? {
                    Some((callee, body)) => self.lambda(body, &callee, keep_lazy),
                    None => Ok(None),
                }
            }
            Expr::Let(defs, body) => self.lambda(body, &interp.bind_let(defs, env), keep_lazy),
            Expr::Local(id) => match env.get(*id) {
                Some(Slot::FnDef(fc)) => {
                    let lambda = Lambda {
                        binders: fc.binders,
                        body: fc.body,
                        env: fc.env.push(fc.self_id, Slot::FnDef(fc.clone())),
                        recursive: fc.recursive,
                    };
                    self.unless_built(lambda, keep_lazy)
                }
                Some(Slot::Thunk(t)) => {
                    let t = t.clone();
                    self.lambda(t.expr, &t.env, keep_lazy)
                }
                _ => Ok(None),
            },
            _ => Ok(None),
        }
    }

    /// `f` for `f[x \in S] == body`. TLC computes a constant one before checking.
    fn fn_def_lambda(
        &self,
        op: OpId,
        leading: &'static [Expr],
        env: &Env,
        keep_lazy: bool,
    ) -> Result<Option<Lambda>> {
        let interp = self.interp;
        let def = &interp.program.ops[op];
        let OpKind::Function(spec) = &def.kind else {
            return Ok(None);
        };
        let lambda = Lambda {
            binders: &spec.binders,
            body: &def.body,
            env: interp.callee_env(op, leading, env)?,
            recursive: spec.recursive,
        };
        self.unless_built(lambda, keep_lazy && !interp.is_constant(op))
    }

    /// `lambda`, unless TLC built it where it evaluated its definition. It builds a function
    /// unless it keeps functions lazy, the function is recursive, or a domain isn't an
    /// enumerated set or an interval (`Tool.evalAppl`, `OPCODE_nrfs`).
    fn unless_built(&self, lambda: Lambda, keep_lazy: bool) -> Result<Option<Lambda>> {
        if keep_lazy || lambda.recursive {
            return Ok(Some(lambda));
        }
        for binder in lambda.binders {
            let Some(set) = &binder.set else {
                return Ok(Some(lambda));
            };
            if !self.interp.eval(set, &lambda.env, self.cx())?.is_enumerated() {
                return Ok(Some(lambda));
            }
        }
        Ok(None)
    }

    /// Walks the body of `lambda` at `arg` as part of the predicate.
    fn apply_lambda(
        &mut self,
        lambda: &Lambda,
        arg: &'static Expr,
        env: &Env,
        acts: &Acts,
    ) -> Result<bool> {
        let x = self.interp.eval(arg, env, self.cx())?.normalize()?;
        let callee =
            self.interp.bind_fn_arg(lambda.binders, &lambda.env, &x, self.cx(), "a function")?;
        self.states(lambda.body, &callee, acts)
    }

    /// `\E`: walks the body for each combination of the sets' elements, in order.
    fn exists(
        &mut self,
        binders: &'static [Binder],
        sets: &[std::sync::Arc<[Value]>],
        body: &'static Expr,
        env: &Env,
        acts: &Acts,
    ) -> Result<bool> {
        let Some((binder, rest)) = binders.split_first() else {
            return self.states(body, env, acts);
        };
        let mut bound = Bound::default();
        for x in sets[0].iter() {
            let env = bound.bind(env, &binder.pattern, x)?.clone();
            if !self.exists(rest, &sets[1..], body, &env, acts)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn guard(&mut self, e: &'static Expr, env: &Env, acts: &Acts) -> Result<bool> {
        if self.interp.eval_bool(e, env, self.cx())? { self.proceed(acts) } else { Ok(true) }
    }

    /// The variable `e` assigns: `x` in an initial state, `x'` in a step.
    fn target(&self, e: &'static Expr, env: &Env) -> Option<usize> {
        match (self.mode, e) {
            (Mode::Init, _) => var_of(e, env),
            (Mode::Next, Expr::PrimedVar(i)) => Some(*i),
            (Mode::Next, Expr::Prime(inner)) => var_of(inner, env),
            (Mode::Next, Expr::Local(id)) => match env.get(*id) {
                Some(Slot::Thunk(t)) => self.target(t.expr, &t.env),
                _ => None,
            },
            _ => None,
        }
    }

    fn assign(&mut self, i: usize, value: Value, acts: &Acts) -> Result<bool> {
        self.building[i] = Some(value);
        self.assigned += 1;
        let more = self.proceed(acts);
        self.building[i] = None;
        self.assigned -= 1;
        more
    }

    /// `UNCHANGED e`: assigns each unassigned variable in `e` its current value, and checks
    /// the rest, in order.
    fn unchanged(&mut self, e: &'static Expr, env: &Env, acts: &Acts) -> Result<bool> {
        let mut items = Vec::new();
        unchanged_items(self.interp, e, env, &mut items)?;
        let mut assigned_here = Vec::new();
        let mut holds = true;
        for item in &items {
            holds = match item {
                Unchanged::Var(i) => match &self.building[*i] {
                    None => {
                        self.building[*i] = Some(self.cur[*i].clone());
                        self.assigned += 1;
                        assigned_here.push(*i);
                        true
                    }
                    Some(v) => *v == self.cur[*i],
                },
                Unchanged::Expr(e, env) => self.interp.unchanged(e, env, self.cx())?,
            };
            if !holds {
                break;
            }
        }
        let more = if holds { self.proceed(acts) } else { Ok(true) };
        for i in assigned_here {
            self.building[i] = None;
            self.assigned -= 1;
        }
        more
    }

    fn proceed(&mut self, acts: &Acts) -> Result<bool> {
        let Some(node) = acts else {
            return self.emit();
        };
        if self.assigned == self.building.len() {
            return self.all_assigned(acts);
        }
        match &node.act {
            Act::Pred(e, env) => self.states(e, env, &node.next),
            Act::Changed(v, env) => {
                if self.interp.unchanged(v, env, self.cx())? {
                    Ok(true)
                } else {
                    self.proceed(&node.next)
                }
            }
        }
    }

    /// Every variable is assigned: what is left is one guard.
    fn all_assigned(&mut self, mut acts: &Acts) -> Result<bool> {
        while let Some(node) = acts {
            let holds = match &node.act {
                Act::Pred(e, env) => self.interp.eval_bool(e, env, self.cx())?,
                Act::Changed(v, env) => !self.interp.unchanged(v, env, self.cx())?,
            };
            if !holds {
                return Ok(true);
            }
            acts = &node.next;
        }
        self.emit()
    }

    fn emit(&mut self) -> Result<bool> {
        let state = match self.mode {
            Mode::Init => {
                let mut state = Vec::with_capacity(self.building.len());
                for (i, v) in self.building.iter().enumerate() {
                    match v {
                        Some(v) => state.push(v.clone()),
                        None => {
                            let name = &self.interp.program.vars[i];
                            return Err(EvalError::new(format!(
                                "the initial predicate doesn't assign {name} a value"
                            )));
                        }
                    }
                }
                state
            }
            Mode::Next => self
                .building
                .iter()
                .zip(self.cur)
                .map(|(b, c)| b.as_ref().unwrap_or(c).clone())
                .collect(),
        };
        (self.out)(state)
    }
}

/// The variable `e` is, through parameters bound to it.
fn var_of(e: &'static Expr, env: &Env) -> Option<usize> {
    match e {
        Expr::Var(i) => Some(*i),
        Expr::Local(id) => match env.get(*id) {
            Some(Slot::Thunk(t)) => var_of(t.expr, &t.env),
            _ => None,
        },
        _ => None,
    }
}

/// The parts of `UNCHANGED e`: variables, through tuples and definitions, and expressions.
fn unchanged_items(
    interp: &Interp,
    e: &'static Expr,
    env: &Env,
    items: &mut Vec<Unchanged>,
) -> Result<()> {
    match e {
        Expr::Var(i) => items.push(Unchanged::Var(*i)),
        Expr::Tuple(parts) => {
            for part in parts {
                unchanged_items(interp, part, env, items)?;
            }
        }
        Expr::Call(op, args) if matches!(interp.program.ops[*op].kind, OpKind::Operator) => {
            let callee = interp.callee_env(*op, args, env)?;
            unchanged_items(interp, &interp.program.ops[*op].body, &callee, items)?;
        }
        Expr::Local(id) => match env.get(*id) {
            Some(Slot::Thunk(t)) => unchanged_items(interp, t.expr, &t.env.clone(), items)?,
            _ => items.push(Unchanged::Expr(e, env.clone())),
        },
        _ => items.push(Unchanged::Expr(e, env.clone())),
    }
    Ok(())
}
