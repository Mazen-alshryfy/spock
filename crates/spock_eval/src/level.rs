//! Levels: which definitions are constants, which read the next state, and which formulas
//! are temporal.
//!
//! SANY gives every expression a level: constant, state, action or temporal. Spock needs three
//! questions of it. A constant definition without parameters is computed once, as TLC does
//! (`SpecProcessor.processConstantDefns`), which also decides how the enumerator treats it. A
//! definition that doesn't read the next state can be remembered while the next state is
//! being built. And splitting a `SPECIFICATION` into its initial predicate and next-state
//! relation needs to know which conjuncts are temporal.

use crate::ir::*;

/// Whether each operator is a constant without parameters.
pub fn constant_ops(program: &Program) -> Vec<bool> {
    // The greatest fixpoint: every body is constant until it reads a state or uses a body that
    // does. A recursive definition is constant unless something in it isn't.
    let mut constant = vec![true; program.ops.len()];
    loop {
        let mut changed = false;
        for (i, def) in program.ops.iter().enumerate() {
            if constant[i]
                && (reads_state(&def.body, &constant) || binders_read_state(&def.kind, &constant))
            {
                constant[i] = false;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    program
        .ops
        .iter()
        .zip(constant)
        .map(|(def, constant)| {
            constant && def.params.is_empty() && !matches!(def.kind, OpKind::Unused)
        })
        .collect()
}

fn binders_read_state(kind: &OpKind, constant: &[bool]) -> bool {
    match kind {
        OpKind::Function(spec) => {
            spec.binders.iter().any(|b| b.set.as_ref().is_some_and(|s| reads_state(s, constant)))
        }
        _ => false,
    }
}

fn reads_state(e: &Expr, constant: &[bool]) -> bool {
    match e {
        Expr::Var(_)
        | Expr::PrimedVar(_)
        | Expr::Prime(_)
        | Expr::Unchanged(_)
        | Expr::Enabled(_)
        | Expr::BoxAction(..)
        | Expr::AngleAction(..)
        | Expr::Temporal(..)
        | Expr::Builtin(Builtin::JavaTime | Builtin::RandomElement, _) => true,
        Expr::Call(op, _) | Expr::ApplyFnDef(op, ..) | Expr::OpArg(OpRef::User { op, .. })
            if !constant[*op] =>
        {
            true
        }
        _ => any_child(e, &mut |child| reads_state(child, constant)),
    }
}

/// Whether each operator reads the next state: it has a prime, `UNCHANGED`, or an action or
/// temporal formula, or uses a definition that does. `ENABLED A` reads only the current state.
pub fn action_ops(program: &Program) -> Vec<bool> {
    let mut action = vec![false; program.ops.len()];
    loop {
        let mut changed = false;
        for (i, def) in program.ops.iter().enumerate() {
            let binders = match &def.kind {
                OpKind::Function(spec) => spec
                    .binders
                    .iter()
                    .any(|b| b.set.as_ref().is_some_and(|s| reads_next(s, &action))),
                _ => false,
            };
            if !action[i] && (binders || reads_next(&def.body, &action)) {
                action[i] = true;
                changed = true;
            }
        }
        if !changed {
            return action;
        }
    }
}

fn reads_next(e: &Expr, action: &[bool]) -> bool {
    match e {
        Expr::PrimedVar(_)
        | Expr::Prime(_)
        | Expr::Unchanged(_)
        | Expr::BoxAction(..)
        | Expr::AngleAction(..)
        | Expr::Temporal(..) => true,
        Expr::Enabled(_) => false,
        Expr::Call(op, _) | Expr::ApplyFnDef(op, ..) | Expr::OpArg(OpRef::User { op, .. })
            if action[*op] =>
        {
            true
        }
        _ => any_child(e, &mut |child| reads_next(child, action)),
    }
}

/// Whether each operator's body is temporal: it has `[]`, `<>`, `~>`, fairness or a temporal
/// quantifier, or uses a definition that does.
pub fn temporal_ops(program: &Program) -> Vec<bool> {
    let mut temporal = vec![false; program.ops.len()];
    loop {
        let mut changed = false;
        for (i, def) in program.ops.iter().enumerate() {
            if !temporal[i] && is_temporal(&def.body, &temporal) {
                temporal[i] = true;
                changed = true;
            }
        }
        if !changed {
            return temporal;
        }
    }
}

pub fn is_temporal(e: &Expr, temporal: &[bool]) -> bool {
    match e {
        Expr::Temporal(..) => true,
        Expr::Call(op, _) | Expr::ApplyFnDef(op, ..) | Expr::OpArg(OpRef::User { op, .. })
            if temporal[*op] =>
        {
            true
        }
        _ => any_child(e, &mut |child| is_temporal(child, temporal)),
    }
}

/// Whether `f` holds for any expression directly inside `e`.
/// Whether `e` refers to the local `id`.
pub fn uses_local(e: &Expr, id: LocalId) -> bool {
    match e {
        Expr::Local(l) | Expr::CallLocal(l, _) | Expr::OpArg(OpRef::Local(l)) if *l == id => true,
        _ => any_child(e, &mut |child| uses_local(child, id)),
    }
}

/// Whether `e` refers to the module operator `op`.
pub fn uses_op(e: &Expr, op: OpId) -> bool {
    match e {
        Expr::Call(o, _) | Expr::ApplyFnDef(o, ..) | Expr::OpArg(OpRef::User { op: o, .. })
            if *o == op =>
        {
            true
        }
        _ => any_child(e, &mut |child| uses_op(child, op)),
    }
}

/// Whether `f` holds for one of `e`'s direct subexpressions.
pub fn any_child(e: &Expr, f: &mut dyn FnMut(&Expr) -> bool) -> bool {
    let binders = |binders: &[Binder], f: &mut dyn FnMut(&Expr) -> bool| {
        binders.iter().any(|b| b.set.as_ref().is_some_and(&mut *f))
    };
    match e {
        Expr::Value(_) | Expr::Var(_) | Expr::PrimedVar(_) | Expr::Local(_) => false,
        Expr::Prime(inner)
        | Expr::Unchanged(inner)
        | Expr::Enabled(inner)
        | Expr::Field(inner, _) => f(inner),
        Expr::CallLocal(_, args)
        | Expr::Call(_, args)
        | Expr::Builtin(_, args)
        | Expr::And(args)
        | Expr::Or(args)
        | Expr::SetEnum(args)
        | Expr::Tuple(args)
        | Expr::Times(args)
        | Expr::Temporal(_, args) => args.iter().any(f),
        Expr::ApplyFnDef(_, leading, arg) => leading.iter().any(&mut *f) || f(arg),
        Expr::OpArg(r) => match r {
            OpRef::User { leading, .. } => leading.iter().any(f),
            OpRef::Lambda { body, .. } => f(body),
            OpRef::Builtin(_) | OpRef::Local(_) => false,
        },
        Expr::If(c, t, e) => f(c) || f(t) || f(e),
        Expr::Case(arms, other) => {
            arms.iter().any(|(g, b)| f(g) || f(b)) || other.as_ref().is_some_and(|o| f(o))
        }
        Expr::Let(defs, body) => {
            defs.iter().any(|d| {
                f(&d.body) || d.function.as_ref().is_some_and(|s| binders(&s.binders, &mut *f))
            }) || f(body)
        }
        Expr::Forall(bs, body)
        | Expr::Exists(bs, body)
        | Expr::FnCons(bs, body)
        | Expr::SetMap(body, bs) => binders(bs, &mut *f) || f(body),
        Expr::Choose(b, body) | Expr::SetFilter(b, body) => {
            binders(std::slice::from_ref(&**b), &mut *f) || f(body)
        }
        Expr::FnApply(a, b)
        | Expr::FnSet(a, b)
        | Expr::BoxAction(a, b)
        | Expr::AngleAction(a, b) => f(a) || f(b),
        Expr::Record(fields) | Expr::RecordSet(fields) => fields.iter().any(|(_, v)| f(v)),
        Expr::Except(base, updates, _) => {
            f(base)
                || updates.iter().any(|u| {
                    u.path.iter().any(|k| matches!(k, ExceptKey::Index(i) if f(i))) || f(&u.value)
                })
        }
    }
}
