//! The reference interpreter: evaluating an expression in a state, or in a pair of states.

use std::sync::{Arc, OnceLock};

use crate::{
    enumerate,
    env::{
        Closure, Cx, Env, FnClosure, OpVal, Slot, StateRef, Thunk, next_reads, note_next_read,
        remember_op, remembered_op,
    },
    error::{EvalError, Result},
    ir::*,
    level,
    value::{FALSE, LazySet, Str, TRUE, Value},
};

pub struct Interp {
    pub program: &'static Program,
    /// Whether each operator is a constant without parameters, computed once.
    constant: Vec<bool>,
    /// Whether each operator reads the next state.
    action: Vec<bool>,
    cache: Vec<OnceLock<Value>>,
}

/// TLA+ equality: lazy sets are compared by their elements.
pub fn values_equal(a: &Value, b: &Value) -> Result<bool> {
    match (a, b) {
        (Value::Lazy(_), _) | (_, Value::Lazy(_)) => {
            Ok(a.clone().normalize()? == b.clone().normalize()?)
        }
        _ => Ok(a == b),
    }
}

pub fn bind_pattern(env: &Env, pattern: &Pattern, x: &Value) -> Result<Env> {
    match pattern {
        Pattern::Name(id) => Ok(env.push(*id, Slot::Value(x.clone()))),
        Pattern::Tuple(ids) => match x {
            Value::Seq(items) if items.len() == ids.len() => {
                let mut env = env.clone();
                for (id, v) in ids.iter().zip(items.iter()) {
                    env = env.push(*id, Slot::Value(v.clone()));
                }
                Ok(env)
            }
            other => Err(EvalError::new(format!("can't bind {} names to {other}", ids.len()))),
        },
    }
}

impl Interp {
    pub fn new(program: &'static Program) -> Self {
        let cache = program.ops.iter().map(|_| OnceLock::new()).collect();
        let (constant, action) = (level::constant_ops(program), level::action_ops(program));
        Self { program, constant, action, cache }
    }

    /// Whether `op` is a constant without parameters, computed once.
    pub fn is_constant(&self, op: OpId) -> bool {
        self.constant[op]
    }

    /// Whether `op` reads the next state.
    pub fn is_action(&self, op: OpId) -> bool {
        self.action[op]
    }

    fn read(&self, state: StateRef, i: usize, primed: bool) -> Result<Value> {
        let name = &self.program.vars[i];
        let tick = if primed { "'" } else { "" };
        match state {
            StateRef::Full(state) => Ok(state[i].clone()),
            StateRef::Partial(state) => {
                note_next_read();
                state[i].clone().ok_or_else(|| {
                    EvalError::new(format!("{name}{tick} is read before it is assigned"))
                })
            }
            StateRef::None if primed => {
                Err(EvalError::new(format!("{name}' where there is no next state")))
            }
            StateRef::None => {
                Err(EvalError::new(format!("variable {name} in a constant expression")))
            }
        }
    }

    pub fn eval_bool(&self, e: &'static Expr, env: &Env, cx: Cx) -> Result<bool> {
        self.eval(e, env, cx)?.as_bool()
    }

    pub fn force(&self, slot: &Slot, cx: Cx) -> Result<Value> {
        match slot {
            Slot::Value(v) => Ok(v.clone()),
            Slot::Thunk(t) => self.force_thunk(t, cx),
            Slot::Op(_) => Err(EvalError::new("an operator where a value was expected")),
            Slot::FnDef(f) => {
                let env = f.env.push(f.self_id, slot.clone());
                self.materialize(f.binders, f.body, &env, cx)
            }
        }
    }

    /// A thunk's value, remembered while the states it read stay the same, as TLC remembers
    /// a lazy value's. While successors are found, a thunk that read only the current state
    /// is remembered for it: `Sum(f, S \ {x})` in a recursive `Sum` is then computed once,
    /// not once per use at each level below.
    fn force_thunk(&self, t: &Arc<Thunk>, cx: Cx) -> Result<Value> {
        let cheap =
            matches!(t.expr, Expr::Value(_) | Expr::Var(_) | Expr::PrimedVar(_) | Expr::Local(_));
        if cheap || (cx.key().is_none() && cx.cur_key().is_none()) {
            return self.eval(t.expr, &t.env, cx);
        }
        if let Some(v) = t.remembered(cx) {
            return Ok(v);
        }
        let before = next_reads();
        let v = self.eval(t.expr, &t.env, cx)?;
        if let Some(key) = cx.remember_under(next_reads() != before) {
            t.remember(key, v.clone());
        }
        Ok(v)
    }

    pub fn eval(&self, e: &'static Expr, env: &Env, cx: Cx) -> Result<Value> {
        match e {
            Expr::Value(v) => Ok(v.clone()),
            Expr::Var(i) => self.read(cx.cur, *i, false),
            Expr::PrimedVar(i) => self.read(cx.next, *i, true),
            Expr::Prime(inner) => match cx.primed() {
                Some(primed) => self.eval(inner, env, primed),
                None => Err(EvalError::new("a primed expression where there is no next state")),
            },
            Expr::Local(id) => match env.get(*id) {
                Some(slot) => self.force(slot, cx),
                None => Err(EvalError::new("internal error: an unbound local")),
            },
            Expr::CallLocal(id, args) => match env.get(*id) {
                Some(Slot::Op(op)) => self.call_op_val(&op.clone(), args, env, cx),
                _ => Err(EvalError::new("internal error: a local operator that isn't one")),
            },
            Expr::Call(op, args) => self.call(*op, args, env, cx),
            Expr::ApplyFnDef(op, leading, arg) => self.apply_fn_def(*op, leading, arg, env, cx),
            Expr::Builtin(b, args) => self.builtin(*b, args, env, cx),
            Expr::OpArg(_) => Err(EvalError::new("an operator where a value was expected")),
            Expr::And(items) => {
                for item in items {
                    if !self.eval_bool(item, env, cx)? {
                        return Ok(FALSE);
                    }
                }
                Ok(TRUE)
            }
            Expr::Or(items) => {
                for item in items {
                    if self.eval_bool(item, env, cx)? {
                        return Ok(TRUE);
                    }
                }
                Ok(FALSE)
            }
            Expr::If(c, t, f) => {
                if self.eval_bool(c, env, cx)? {
                    self.eval(t, env, cx)
                } else {
                    self.eval(f, env, cx)
                }
            }
            Expr::Case(arms, other) => {
                for (guard, body) in arms {
                    if self.eval_bool(guard, env, cx)? {
                        return self.eval(body, env, cx);
                    }
                }
                match other {
                    Some(other) => self.eval(other, env, cx),
                    None => Err(EvalError::new("no CASE arm applies")),
                }
            }
            Expr::Let(defs, body) => self.eval(body, &self.bind_let(defs, env), cx),
            Expr::Forall(binders, body) => {
                let mut holds = true;
                self.for_each_binding(binders, env, cx, &mut |env| {
                    holds = self.eval_bool(body, env, cx)?;
                    Ok(holds)
                })?;
                Ok(Value::Bool(holds))
            }
            Expr::Exists(binders, body) => {
                let mut found = false;
                self.for_each_binding(binders, env, cx, &mut |env| {
                    found = self.eval_bool(body, env, cx)?;
                    Ok(!found)
                })?;
                Ok(Value::Bool(found))
            }
            Expr::Choose(binder, body) => {
                let set = self.binder_set(binder, env, cx)?;
                let mut bound = Bound::default();
                for x in set.iter() {
                    if self.eval_bool(body, bound.bind(env, &binder.pattern, x)?, cx)? {
                        return Ok(x.clone());
                    }
                }
                Err(EvalError::new("CHOOSE found no element that satisfies its predicate"))
            }
            Expr::SetEnum(items) => Ok(Value::set(self.eval_all(items, env, cx)?)),
            Expr::SetFilter(binder, pred) => {
                let mut kept = Vec::new();
                let mut bound = Bound::default();
                for x in self.binder_set(binder, env, cx)?.iter() {
                    if self.eval_bool(pred, bound.bind(env, &binder.pattern, x)?, cx)? {
                        kept.push(x.clone());
                    }
                }
                Ok(Value::Set(kept.into()))
            }
            Expr::SetMap(body, binders) => {
                let mut elements = Vec::new();
                self.for_each_binding(binders, env, cx, &mut |env| {
                    elements.push(self.eval(body, env, cx)?.normalize()?);
                    Ok(true)
                })?;
                Ok(Value::set(elements))
            }
            Expr::Tuple(items) => Ok(Value::seq(self.eval_all(items, env, cx)?)),
            Expr::FnCons(binders, body) => self.materialize(binders, body, env, cx),
            Expr::FnApply(f, arg) => {
                if let Expr::Local(id) = &**f
                    && let Some(Slot::FnDef(fc)) = env.get(*id)
                {
                    let fc = fc.clone();
                    let x = self.eval(arg, env, cx)?.normalize()?;
                    return self.apply_let_fn(&fc, x, cx);
                }
                // TLC applies a function without building it (`Tool.evalAppl`, `OPCODE_fa`
                // keeps it lazy), so `[n \in Nat |-> e][x]` evaluates `e` once.
                if let Expr::FnCons(binders, body) = &**f {
                    let x = self.eval(arg, env, cx)?.normalize()?;
                    let callee = self.bind_fn_arg(binders, env, &x, cx, "a function")?;
                    return self.eval(body, &callee, cx);
                }
                let f = self.eval(f, env, cx)?;
                f.apply(&self.eval(arg, env, cx)?)
            }
            Expr::FnSet(s, t) => {
                Ok(Value::lazy(LazySet::Functions(self.eval(s, env, cx)?, self.eval(t, env, cx)?)))
            }
            Expr::Record(fields) => {
                let mut values = Vec::with_capacity(fields.len());
                for (name, value) in fields {
                    values.push((*name, self.eval(value, env, cx)?.normalize()?));
                }
                Ok(Value::record(values))
            }
            Expr::RecordSet(fields) => {
                let mut sets: Vec<(Str, Value)> = Vec::with_capacity(fields.len());
                for (name, set) in fields {
                    sets.push((*name, self.eval(set, env, cx)?));
                }
                sets.sort_by(|a, b| a.0.cmp(b.0));
                Ok(Value::lazy(LazySet::Records(sets)))
            }
            Expr::Field(record, name) => self.eval(record, env, cx)?.apply(&Value::Str(name)),
            Expr::Except(base, updates, at) => {
                let mut value = self.eval(base, env, cx)?.normalize()?;
                for update in updates {
                    let mut keys = Vec::with_capacity(update.path.len());
                    for key in &update.path {
                        keys.push(match key {
                            ExceptKey::Index(e) => self.eval(e, env, cx)?.normalize()?,
                            ExceptKey::Field(name) => Value::Str(name),
                        });
                    }
                    value = self.update_path(&value, &keys, &update.value, *at, env, cx)?;
                }
                Ok(value)
            }
            Expr::Times(sets) => {
                let mut values = Vec::with_capacity(sets.len());
                for set in sets {
                    values.push(self.eval(set, env, cx)?);
                }
                Ok(Value::lazy(LazySet::Product(values)))
            }
            Expr::Unchanged(inner) => Ok(Value::Bool(self.unchanged(inner, env, cx)?)),
            Expr::Enabled(action) => match cx.cur {
                StateRef::Full(cur) => {
                    let mut enabled = false;
                    enumerate::successors(self, action, env, cur, &mut |_| {
                        enabled = true;
                        Ok(false)
                    })?;
                    Ok(Value::Bool(enabled))
                }
                _ => Err(EvalError::new("ENABLED where the current state isn't complete")),
            },
            Expr::BoxAction(a, v) => {
                Ok(Value::Bool(self.eval_bool(a, env, cx)? || self.unchanged(v, env, cx)?))
            }
            Expr::AngleAction(a, v) => {
                Ok(Value::Bool(self.eval_bool(a, env, cx)? && !self.unchanged(v, env, cx)?))
            }
            Expr::Temporal(..) => {
                Err(EvalError::new("a temporal formula can't be evaluated on states"))
            }
        }
    }

    fn eval_all(&self, items: &'static [Expr], env: &Env, cx: Cx) -> Result<Vec<Value>> {
        items.iter().map(|item| self.eval(item, env, cx)?.normalize()).collect()
    }

    /// Whether `e` has the same value in the next state as in this one.
    pub fn unchanged(&self, e: &'static Expr, env: &Env, cx: Cx) -> Result<bool> {
        let Some(primed) = cx.primed() else {
            return Err(EvalError::new("UNCHANGED where there is no next state"));
        };
        values_equal(&self.eval(e, env, cx)?, &self.eval(e, env, primed)?)
    }

    fn update_path(
        &self,
        value: &Value,
        keys: &[Value],
        new: &'static Expr,
        at: LocalId,
        env: &Env,
        cx: Cx,
    ) -> Result<Value> {
        let (key, rest) = keys.split_first().expect("an EXCEPT path has a key");
        if !value.is_function() {
            return Err(EvalError::new(format!("EXCEPT on {}: {value}", value.kind())));
        }
        if !value.in_domain(key) {
            return Ok(value.clone());
        }
        let old = value.apply(key)?;
        let updated = if rest.is_empty() {
            self.eval(new, &env.push(at, Slot::Value(old)), cx)?.normalize()?
        } else {
            self.update_path(&old, rest, new, at, env, cx)?
        };
        value.except(key, updated)
    }

    pub(crate) fn binder_set(
        &self,
        binder: &'static Binder,
        env: &Env,
        cx: Cx,
    ) -> Result<Arc<[Value]>> {
        match &binder.set {
            Some(set) => self.eval(set, env, cx)?.elements(),
            None => Err(EvalError::new("a bound variable without a set can't be enumerated")),
        }
    }

    /// Calls `f` with the environment of each binding, in order, until it returns `false`.
    /// Every set is evaluated once, before binding: a bound's set can't use the names bound
    /// before it.
    pub fn for_each_binding(
        &self,
        binders: &'static [Binder],
        env: &Env,
        cx: Cx,
        f: &mut dyn FnMut(&Env) -> Result<bool>,
    ) -> Result<()> {
        let mut sets = Vec::with_capacity(binders.len());
        for binder in binders {
            sets.push(self.binder_set(binder, env, cx)?);
        }
        bind_each(binders, &sets, env, &mut |env, _| f(env)).map(|_| ())
    }

    /// The function `[binders |-> body]`. With several binders, its arguments are tuples.
    fn materialize(
        &self,
        binders: &'static [Binder],
        body: &'static Expr,
        env: &Env,
        cx: Cx,
    ) -> Result<Value> {
        let mut sets = Vec::with_capacity(binders.len());
        for binder in binders {
            sets.push(self.binder_set(binder, env, cx)?);
        }
        let mut pairs = Vec::new();
        bind_each(binders, &sets, env, &mut |env, chosen| {
            let key =
                if chosen.len() == 1 { chosen[0].clone() } else { Value::seq(chosen.to_vec()) };
            pairs.push((key, self.eval(body, env, cx)?.normalize()?));
            Ok(true)
        })?;
        Ok(Value::function(pairs))
    }

    /// Binds a function definition's bound variables to an argument in its domain.
    pub(crate) fn bind_fn_arg(
        &self,
        binders: &'static [Binder],
        env: &Env,
        x: &Value,
        cx: Cx,
        what: &str,
    ) -> Result<Env> {
        let outside = || EvalError::new(format!("{x} is not in the domain of {what}"));
        let parts: Vec<Value> = match x {
            _ if binders.len() == 1 => vec![x.clone()],
            Value::Seq(items) if items.len() == binders.len() => items.to_vec(),
            _ => return Err(outside()),
        };
        let mut bound = env.clone();
        for (binder, part) in binders.iter().zip(&parts) {
            if let Some(set) = &binder.set
                && !self.eval(set, env, cx)?.contains(part)?
            {
                return Err(outside());
            }
            bound = bind_pattern(&bound, &binder.pattern, part)?;
        }
        Ok(bound)
    }

    fn apply_fn_def(
        &self,
        op: OpId,
        leading: &'static [Expr],
        arg: &'static Expr,
        env: &Env,
        cx: Cx,
    ) -> Result<Value> {
        let x = self.eval(arg, env, cx)?.normalize()?;
        if let Some(f) = self.cache[op].get() {
            return f.apply(&x);
        }
        let def = &self.program.ops[op];
        let OpKind::Function(FnSpec { binders, .. }) = &def.kind else {
            return Err(EvalError::new(format!(
                "internal error: {} is not a function definition",
                def.name
            )));
        };
        let callee = self.callee_env(op, leading, env)?;
        let callee = self.bind_fn_arg(binders, &callee, &x, cx, def.name)?;
        self.eval(&def.body, &callee, cx).map_err(|e| e.context(def.name))
    }

    /// `f[x]` for `LET f[x \in S] == body`. Applications are remembered while the states they
    /// read can't change, so a recursive definition such as `trcl[n-1][x, y]` in a transitive
    /// closure computes each `trcl[k]` once, where TLC computes only the entries it applies.
    fn apply_let_fn(&self, fc: &Arc<FnClosure>, x: Value, cx: Cx) -> Result<Value> {
        if let Some(v) = fc.memo.lock().expect("a memo").get(cx, &x) {
            return Ok(v);
        }
        let before = next_reads();
        let callee = fc.env.push(fc.self_id, Slot::FnDef(fc.clone()));
        let callee = self.bind_fn_arg(fc.binders, &callee, &x, cx, "a LET function")?;
        let v = self.eval(fc.body, &callee, cx)?;
        if let Some(key) = cx.remember_under(next_reads() != before) {
            fc.memo.lock().expect("a memo").insert(key, x, v.clone());
        }
        Ok(v)
    }

    /// Whether `x` is in the set `set` denotes, without enumerating the set where its
    /// expression says how to test membership.
    pub fn member(&self, x: &Value, set: &'static Expr, env: &Env, cx: Cx) -> Result<bool> {
        match set {
            Expr::SetFilter(binder, pred) => {
                let Some(base) = &binder.set else {
                    return Err(EvalError::new("a set filter needs a bound set"));
                };
                Ok(self.member(x, base, env, cx)?
                    && self.eval_bool(pred, &bind_pattern(env, &binder.pattern, x)?, cx)?)
            }
            Expr::Builtin(Builtin::SetMinus, args) => {
                Ok(self.member(x, &args[0], env, cx)? && !self.member(x, &args[1], env, cx)?)
            }
            Expr::Builtin(Builtin::Cap, args) => {
                Ok(self.member(x, &args[0], env, cx)? && self.member(x, &args[1], env, cx)?)
            }
            Expr::Builtin(Builtin::Cup, args) => {
                Ok(self.member(x, &args[0], env, cx)? || self.member(x, &args[1], env, cx)?)
            }
            // Some set in S has x, tested without enumerating those sets, as TLC tests it
            // (`UnionValue.member`): `UNION {[D -> Int]}` can't be enumerated.
            Expr::Builtin(Builtin::BigUnion, args) => {
                if let Expr::SetEnum(sets) = &args[0] {
                    for set in sets {
                        if self.member(x, set, env, cx)? {
                            return Ok(true);
                        }
                    }
                    return Ok(false);
                }
                for set in self.eval(&args[0], env, cx)?.elements()?.iter() {
                    if set.contains(x)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Expr::Builtin(Builtin::Powerset, args) => {
                if !x.is_set() {
                    return Ok(false);
                }
                for e in x.elements()?.iter() {
                    if !self.member(e, &args[0], env, cx)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Expr::Builtin(Builtin::Seq, args) => match x {
                Value::Seq(items) => {
                    for item in items.iter() {
                        if !self.member(item, &args[0], env, cx)? {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
                _ => Ok(false),
            },
            Expr::FnSet(domain, range) => {
                if !x.is_function() || !values_equal(&x.domain()?, &self.eval(domain, env, cx)?)? {
                    return Ok(false);
                }
                for (_, v) in x.pairs()? {
                    if !self.member(&v, range, env, cx)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Expr::RecordSet(fields) => match x {
                Value::Record(values) if values.len() == fields.len() => {
                    for (name, field_set) in fields {
                        let Ok(i) = values.binary_search_by(|(f, _)| f.cmp(name)) else {
                            return Ok(false);
                        };
                        if !self.member(&values[i].1, field_set, env, cx)? {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
                _ => Ok(false),
            },
            Expr::Times(sets) => match x {
                Value::Seq(items) if items.len() == sets.len() => {
                    for (item, s) in items.iter().zip(sets) {
                        if !self.member(item, s, env, cx)? {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
                _ => Ok(false),
            },
            Expr::Call(op, args) if matches!(self.program.ops[*op].kind, OpKind::Operator) => {
                // A constant is computed once; one that can't be enumerated is unfolded.
                if args.is_empty() && self.constant[*op] {
                    if let Some(v) = self.cache[*op].get() {
                        return v.contains(x);
                    }
                    if let Ok(v) = self.call(*op, args, env, cx) {
                        return v.contains(x);
                    }
                }
                let callee = self.callee_env(*op, args, env)?;
                self.member(x, &self.program.ops[*op].body, &callee, cx)
            }
            Expr::Local(id) => match env.get(*id) {
                Some(Slot::Thunk(t)) => self.member(x, t.expr, &t.env.clone(), cx),
                _ => self.eval(set, env, cx)?.contains(x),
            },
            Expr::Let(defs, body) => self.member(x, body, &self.bind_let(defs, env), cx),
            _ => self.eval(set, env, cx)?.contains(x),
        }
    }

    pub fn bind_let(&self, defs: &'static [LetDef], env: &Env) -> Env {
        let mut env = env.clone();
        for def in defs {
            let slot = if let Some(spec) = &def.function {
                Slot::FnDef(Arc::new(FnClosure {
                    binders: &spec.binders,
                    recursive: spec.recursive,
                    body: &def.body,
                    env: env.clone(),
                    self_id: def.id,
                    memo: Default::default(),
                }))
            } else if def.params.is_empty() {
                Slot::thunk(&def.body, env.clone())
            } else {
                let closure = Closure {
                    params: &def.params,
                    body: &def.body,
                    env: env.clone(),
                    self_id: Some(def.id),
                };
                Slot::Op(OpVal::Closure(Arc::new(closure)))
            };
            env = env.push(def.id, slot);
        }
        env
    }

    /// What a parameter is bound to for an argument: an operator, a value, or a thunk.
    pub fn arg_slot(&self, param: Param, arg: &'static Expr, env: &Env) -> Result<Slot> {
        Ok(match arg {
            Expr::OpArg(r) => Slot::Op(self.op_val(r, env)?),
            Expr::Local(id) => match env.get(*id) {
                Some(slot) => slot.clone(),
                None => return Err(EvalError::new("internal error: an unbound local")),
            },
            _ if param.arity > 0 => {
                return Err(EvalError::new("expected an operator as an argument"));
            }
            Expr::Value(v) => Slot::Value(v.clone()),
            _ => Slot::thunk(arg, env.clone()),
        })
    }

    fn op_val(&self, r: &'static OpRef, env: &Env) -> Result<OpVal> {
        Ok(match r {
            OpRef::User { op, leading } => {
                let mut slots = Vec::with_capacity(leading.len());
                for e in leading {
                    slots.push(self.arg_slot(Param { id: 0, arity: 0 }, e, env)?);
                }
                OpVal::User { op: *op, leading: slots.into() }
            }
            OpRef::Builtin(b) => OpVal::Builtin(*b),
            OpRef::Local(id) => match env.get(*id) {
                Some(Slot::Op(op)) => op.clone(),
                _ => return Err(EvalError::new("expected an operator as an argument")),
            },
            OpRef::Lambda { params, body } => {
                OpVal::Closure(Arc::new(Closure { params, body, env: env.clone(), self_id: None }))
            }
        })
    }

    /// The operator an argument passes.
    pub fn op_arg(&self, arg: &'static Expr, env: &Env) -> Result<OpVal> {
        match self.arg_slot(Param { id: 0, arity: 1 }, arg, env)? {
            Slot::Op(op) => Ok(op),
            _ => Err(EvalError::new("expected an operator as an argument")),
        }
    }

    /// The environment a module operator's body is evaluated in, its parameters bound.
    pub fn callee_env(&self, op: OpId, args: &'static [Expr], env: &Env) -> Result<Env> {
        let mut callee = Env::default();
        for (p, a) in self.program.ops[op].params.iter().zip(args) {
            callee = callee.push(p.id, self.arg_slot(*p, a, env)?);
        }
        Ok(callee)
    }

    /// An operator's value. Without parameters, its value depends only on the states: a
    /// constant definition is computed once, as TLC computes it before checking, and any
    /// other is remembered while the states it reads stay the same. One that doesn't read the
    /// next state is remembered while successors of its state are found, so GameOfLife's
    /// `sc`, passed to `Sum` and applied to eight points, is built once per state.
    pub fn call(&self, op: OpId, args: &'static [Expr], env: &Env, cx: Cx) -> Result<Value> {
        if !args.is_empty() {
            let callee = self.callee_env(op, args, env)?;
            return self.eval_def(&self.program.ops[op], &callee, cx);
        }
        if self.constant[op] {
            if let Some(v) = self.cache[op].get() {
                return Ok(v.clone());
            }
            let value = self.eval_def(&self.program.ops[op], &Env::default(), cx)?;
            let _ = self.cache[op].set(value.clone());
            return Ok(value);
        }
        let key = if self.action[op] { cx.key() } else { cx.cur_key() };
        let Some(key) = key else {
            return self.eval_def(&self.program.ops[op], &Env::default(), cx);
        };
        if let Some(v) = remembered_op(key, op) {
            return Ok(v);
        }
        let value = self.eval_def(&self.program.ops[op], &Env::default(), cx)?;
        remember_op(key, op, value.clone());
        Ok(value)
    }

    fn eval_def(&self, def: &'static OpDef, callee: &Env, cx: Cx) -> Result<Value> {
        let value = match &def.kind {
            OpKind::Operator => self.eval(&def.body, callee, cx),
            OpKind::Function(spec) => self.materialize(&spec.binders, &def.body, callee, cx),
            OpKind::Unused => {
                return Err(EvalError::new(format!("internal error: {} was not loaded", def.name)));
            }
        };
        value.map_err(|e| e.context(def.name))
    }

    /// Where an operator value's body is evaluated, and the body. `None` for a built-in.
    pub fn op_val_body(&self, op: &OpVal, args: Vec<Slot>) -> Option<(Env, &'static OpDef)> {
        match op {
            OpVal::User { op: id, leading } => {
                let def = &self.program.ops[*id];
                let mut callee = Env::default();
                for (p, slot) in def.params.iter().zip(leading.iter().cloned().chain(args)) {
                    callee = callee.push(p.id, slot);
                }
                Some((callee, def))
            }
            OpVal::Builtin(_) | OpVal::Closure(_) => None,
        }
    }

    fn closure_env(&self, op: &OpVal, c: &Closure, args: Vec<Slot>) -> Env {
        let mut callee = c.env.clone();
        if let Some(id) = c.self_id {
            callee = callee.push(id, Slot::Op(op.clone()));
        }
        for (p, slot) in c.params.iter().zip(args) {
            callee = callee.push(p.id, slot);
        }
        callee
    }

    /// The environment and body an operator value's application is evaluated in, for the
    /// enumerator, which treats the body as an action. `None` for a built-in.
    pub fn op_val_action(
        &self,
        op: &OpVal,
        args: &'static [Expr],
        env: &Env,
    ) -> Result<Option<(Env, &'static Expr)>> {
        let mut slots = Vec::with_capacity(args.len());
        let params: &[Param] = match op {
            OpVal::User { op: id, leading } => &self.program.ops[*id].params[leading.len()..],
            OpVal::Closure(c) => c.params,
            OpVal::Builtin(_) => return Ok(None),
        };
        for (p, a) in params.iter().zip(args) {
            slots.push(self.arg_slot(*p, a, env)?);
        }
        Ok(match op {
            OpVal::User { .. } => match self.op_val_body(op, slots) {
                Some((callee, def)) if matches!(def.kind, OpKind::Operator) => {
                    Some((callee, &def.body))
                }
                _ => None,
            },
            OpVal::Closure(c) => Some((self.closure_env(op, c, slots), c.body)),
            OpVal::Builtin(_) => None,
        })
    }

    fn call_op_val(&self, op: &OpVal, args: &'static [Expr], env: &Env, cx: Cx) -> Result<Value> {
        if let OpVal::Builtin(b) = op {
            return self.builtin(*b, args, env, cx);
        }
        let params: &[Param] = match op {
            OpVal::User { op: id, leading } => &self.program.ops[*id].params[leading.len()..],
            OpVal::Closure(c) => c.params,
            OpVal::Builtin(_) => unreachable!("handled above"),
        };
        let mut slots = Vec::with_capacity(args.len());
        for (p, a) in params.iter().zip(args) {
            slots.push(self.arg_slot(*p, a, env)?);
        }
        self.apply_op(op, slots, cx)
    }

    /// Applies an operator value to arguments that are already bound.
    pub fn apply_op(&self, op: &OpVal, args: Vec<Slot>, cx: Cx) -> Result<Value> {
        match op {
            OpVal::User { .. } => {
                let (callee, def) = self.op_val_body(op, args).expect("a module operator");
                self.eval_def(def, &callee, cx)
            }
            OpVal::Closure(c) => self.eval(c.body, &self.closure_env(op, c, args), cx),
            OpVal::Builtin(b) => {
                let mut values = Vec::with_capacity(args.len());
                for slot in &args {
                    values.push(self.force(slot, cx)?);
                }
                self.apply_builtin(*b, values)
            }
        }
    }
}

/// A bound variable's binding, reused from one element to the next while nothing holds it.
#[derive(Default)]
pub(crate) struct Bound(Option<Env>);

impl Bound {
    /// `env` with the pattern bound to `x`.
    pub(crate) fn bind(&mut self, env: &Env, pattern: &Pattern, x: &Value) -> Result<&Env> {
        let reused = matches!(pattern, Pattern::Name(_))
            && self.0.as_mut().is_some_and(|bound| bound.rebind(Slot::Value(x.clone())));
        if !reused {
            self.0 = Some(bind_pattern(env, pattern, x)?);
        }
        Ok(self.0.as_ref().expect("bound above"))
    }
}

/// Binds each combination of the sets' elements, in order, until `f` returns `false`.
/// Returns whether every combination was visited.
fn bind_each(
    binders: &[Binder],
    sets: &[Arc<[Value]>],
    env: &Env,
    f: &mut dyn FnMut(&Env, &[Value]) -> Result<bool>,
) -> Result<bool> {
    fn go(
        binders: &[Binder],
        sets: &[Arc<[Value]>],
        env: &Env,
        chosen: &mut Vec<Value>,
        f: &mut dyn FnMut(&Env, &[Value]) -> Result<bool>,
    ) -> Result<bool> {
        let Some((binder, rest)) = binders.split_first() else {
            return f(env, chosen);
        };
        let mut bound = Bound::default();
        for x in sets[0].iter() {
            let env = bound.bind(env, &binder.pattern, x)?;
            chosen.push(x.clone());
            let more = go(rest, &sets[1..], env, chosen, f)?;
            chosen.pop();
            if !more {
                return Ok(false);
            }
        }
        Ok(true)
    }
    go(binders, sets, env, &mut Vec::with_capacity(binders.len()), f)
}
