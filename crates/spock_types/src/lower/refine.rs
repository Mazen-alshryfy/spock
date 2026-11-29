//! Refinement (RFD0005): `refines = [s via f]` lowered to what the IR has. Whether one of
//! `s`'s actions steps from `x` to `y` is `enabled` of an action made here, which takes the
//! action's step and requires that it reach `y`. The steps' check is then a step property,
//! and the initial states' and the fairness's are temporal properties.

use spock_ir::{
    self as ir, ActionId, BinOp, ExprKind as K, FnId, LocalId, Step, Temporal, Ty, UnOp,
};
use spock_syntax::ast;

use super::{Callable, Lowerer, R, err};

/// A refinement being lowered.
struct Refined {
    /// `refines consensus::main via State::as_consensus`.
    name: String,
    /// The function from the model's states to the spec's.
    map: FnId,
    /// The model's state type, and the spec's.
    low: Ty,
    high: Ty,
    bool_ty: Ty,
    /// Where `refines` names it: the span of everything made for it.
    at: ir::Span,
}

impl Refined {
    fn expr(&self, kind: K, ty: Ty) -> ir::Expr {
        ir::Expr { kind, ty, span: self.at }
    }

    fn bool(&self, kind: K) -> ir::Expr {
        self.expr(kind, self.bool_ty)
    }

    fn binary(&self, op: BinOp, a: ir::Expr, b: ir::Expr) -> ir::Expr {
        self.bool(K::Binary(op, Box::new(a), Box::new(b)))
    }

    /// `f(state)`: the spec's state.
    fn mapped(&self, state: ir::Expr) -> ir::Expr {
        self.expr(K::Call(self.map, vec![state]), self.high)
    }

    fn let_in(&self, local: LocalId, value: ir::Expr, body: ir::Expr) -> ir::Expr {
        let ty = body.ty;
        self.expr(K::Let { local, value: Box::new(value), body: Box::new(body) }, ty)
    }

    /// Takes `action(args)`'s steps to `local` that satisfy `cond`.
    fn bind_if(
        &self,
        local: LocalId,
        action: ActionId,
        args: Vec<ir::Expr>,
        cond: ir::Expr,
    ) -> Step {
        let yielded = self.expr(K::Local(local), self.high);
        Step::Bind {
            local,
            action,
            args,
            then: Box::new(Step::If {
                cond,
                then: Box::new(Step::Yield(yielded)),
                otherwise: Box::new(Step::Stop),
            }),
        }
    }
}

/// The locals of a function or action being made.
struct Frame {
    locals: Vec<ir::Local>,
    at: ir::Span,
}

impl Frame {
    fn new(r: &Refined) -> Frame {
        Frame { locals: Vec::new(), at: r.at }
    }

    fn add(&mut self, name: &str, ty: Ty) -> LocalId {
        self.locals.push(ir::Local { name: name.to_owned(), ty, span: self.at });
        LocalId(self.locals.len() as u32 - 1)
    }

    fn get(&self, id: LocalId) -> ir::Expr {
        ir::Expr { kind: K::Local(id), ty: self.locals[id.index()].ty, span: self.at }
    }
}

impl<'a> Lowerer<'a> {
    /// Adds `refines = [s via f]`'s checks to the model: a step property for the steps, and
    /// temporal properties for the initial states and each of `s`'s fairness conditions.
    pub(super) fn refinement(
        &mut self,
        r: &'a ast::Refinement,
        state: Ty,
        m: &mut ir::Model,
    ) -> R<()> {
        let (spec, unit) = self.find_spec(&r.spec)?;
        let settings = self.spec_settings(spec, unit)?;
        let (init, next, high) =
            self.in_unit(unit, |this| this.behavior(&settings, "spec", &spec.name))?;
        let fairness = self.in_unit(unit, |this| this.behavior_fairness(&settings, high))?;
        let map = match self.callables.get(&self.qualify(&r.map)).cloned() {
            Some(Callable::Fn { id, params, ret }) if params == [state] && ret == high => id,
            _ => {
                return err(
                    r.map.span,
                    format!(
                        "{} must be fn(self) -> {} to map the model's states to {}'s",
                        r.map.text(),
                        self.show(high),
                        r.spec.text()
                    ),
                );
            }
        };
        let refined = Refined {
            name: format!("refines {} via {}", r.spec.text(), r.map.text()),
            map,
            low: state,
            high,
            bool_ty: self.bool_ty(),
            at: self.sp(r.span),
        };
        let steps = self.refined_steps(&refined, next);
        m.step_properties.push(steps);
        let init = self.refined_init(&refined, init);
        m.properties.push(init);
        for (k, f) in fairness.iter().enumerate() {
            let name = match fairness.len() {
                1 => format!("{}: fairness", refined.name),
                _ => format!("{}: fairness {}", refined.name, k + 1),
            };
            let fair = self.refined_fairness(&refined, f, name);
            m.properties.push(fair);
        }
        Ok(())
    }

    /// `f(self) == f(next) || enabled(next_to(f(self), f(next)))`: each step leaves the
    /// mapped state unchanged or is a step of the spec's next-state relation.
    fn refined_steps(&mut self, r: &Refined, next: ActionId) -> FnId {
        let to = self.action_to(r, next, None);
        let mut frame = Frame::new(r);
        let (x, y) = (frame.add("self", r.low), frame.add("next", r.low));
        let (fx, fy) = (frame.add("mapped", r.high), frame.add("mapped_next", r.high));
        let unchanged = r.binary(BinOp::Eq, frame.get(fx), frame.get(fy));
        let steps = r.bool(K::Enabled(to, vec![frame.get(fx), frame.get(fy)]));
        let body = r.binary(BinOp::Or, unchanged, steps);
        let body = r.let_in(fy, r.mapped(frame.get(y)), body);
        let body = r.let_in(fx, r.mapped(frame.get(x)), body);
        self.add_fn(r, r.name.clone(), 2, frame, body)
    }

    /// `enabled(init_to(f(self)))`, a state predicate, which holds of a behavior when it holds
    /// of its first state: each initial state maps to an initial state of the spec.
    fn refined_init(&mut self, r: &Refined, init: ActionId) -> ir::Property {
        let to = {
            let mut frame = Frame::new(r);
            let (target, step) = (frame.add("target", r.high), frame.add("step", r.high));
            let reached = r.binary(BinOp::Eq, frame.get(step), frame.get(target));
            let body = r.bind_if(step, init, Vec::new(), reached);
            let name = format!("{} (to a state)", self.program.actions[init.index()].name);
            self.add_action(name, 1, frame, body)
        };
        let mut frame = Frame::new(r);
        let x = frame.add("self", r.low);
        let body = r.bool(K::Enabled(to, vec![r.mapped(frame.get(x))]));
        let check = self.add_fn(r, format!("{} (initial states)", r.name), 1, frame, body);
        ir::Property {
            name: format!("{}: initial states", r.name),
            locals: Vec::new(),
            formula: Temporal::State(check, Vec::new()),
            span: r.at,
        }
    }

    /// One of the spec's fairness conditions, of the mapped behavior. `weakly_fair(a)` is
    /// `always(eventually(!enabled <a>)) || always(eventually(<a>))` and `strongly_fair(a)` is
    /// `eventually(always(!enabled <a>)) || always(eventually(<a>))`, where `<a>` is a step of
    /// `a` that changes what the fairness says it must change, read through the mapping.
    fn refined_fairness(&mut self, r: &Refined, f: &ir::Fairness, name: String) -> ir::Property {
        let action = &self.program.actions[f.action.index()];
        let action_name = action.name.clone();
        // The action's parameters after `self`, which the fairness's arguments give.
        let params: Vec<Ty> =
            action.locals[1..action.params as usize].iter().map(|l| l.ty).collect();
        let moves = self.action_moves(r, f.action, f.changes);
        let to = self.action_to(r, f.action, Some(f.changes));
        let kind = if f.strong { "strongly_fair" } else { "weakly_fair" };
        // `!enabled <a>`, of a state and the arguments.
        let disabled = {
            let mut frame = Frame::new(r);
            let x = frame.add("self", r.low);
            let args: Vec<LocalId> = params.iter().map(|ty| frame.add("arg", *ty)).collect();
            let fx = frame.add("mapped", r.high);
            let mut call = vec![frame.get(fx)];
            call.extend(args.iter().map(|a| frame.get(*a)));
            let enabled = r.bool(K::Enabled(moves, call));
            let body = r.let_in(
                fx,
                r.mapped(frame.get(x)),
                r.bool(K::Unary(UnOp::Not, Box::new(enabled))),
            );
            let name = format!("{} ({kind} {action_name}, disabled)", r.name);
            self.add_fn(r, name, 1 + params.len() as u32, frame, body)
        };
        // `<a>`, of a step and the arguments.
        let taken = {
            let mut frame = Frame::new(r);
            let (x, y) = (frame.add("self", r.low), frame.add("next", r.low));
            let args: Vec<LocalId> = params.iter().map(|ty| frame.add("arg", *ty)).collect();
            let (fx, fy) = (frame.add("mapped", r.high), frame.add("mapped_next", r.high));
            let mut call = vec![frame.get(fx)];
            call.extend(args.iter().map(|a| frame.get(*a)));
            call.push(frame.get(fy));
            let body = r.bool(K::Enabled(to, call));
            let body = r.let_in(fy, r.mapped(frame.get(y)), body);
            let body = r.let_in(fx, r.mapped(frame.get(x)), body);
            let name = format!("{} ({kind} {action_name}, taken)", r.name);
            self.add_fn(r, name, 2 + params.len() as u32, frame, body)
        };
        let always = |t: Temporal| Temporal::Always(Box::new(t));
        let eventually = |t: Temporal| Temporal::Eventually(Box::new(t));
        let disabled = Temporal::State(disabled, f.args.clone());
        let taken = always(eventually(Temporal::Step(taken, f.args.clone())));
        let disabled =
            if f.strong { eventually(always(disabled)) } else { always(eventually(disabled)) };
        let formula = f
            .binders
            .iter()
            .rev()
            .fold(Temporal::Or(vec![disabled, taken]), |inner, (local, domain)| {
                Temporal::All(*local, domain.clone(), Box::new(inner))
            });
        ir::Property { name, locals: f.locals.clone(), formula, span: r.at }
    }

    /// An action `(self, args.., target)` of the spec's state that takes `action(self,
    /// args..)`'s step when it reaches `target`. With `changes`, the step must also change
    /// what the fairness says (`Some(None)`: the state).
    fn action_to(
        &mut self,
        r: &Refined,
        action: ActionId,
        changes: Option<Option<FnId>>,
    ) -> ActionId {
        let params: Vec<Ty> = {
            let a = &self.program.actions[action.index()];
            a.locals[..a.params as usize].iter().map(|l| l.ty).collect()
        };
        let mut frame = Frame::new(r);
        let args: Vec<LocalId> = params.iter().map(|ty| frame.add("arg", *ty)).collect();
        let (target, step) = (frame.add("target", r.high), frame.add("step", r.high));
        let mut cond = r.binary(BinOp::Eq, frame.get(step), frame.get(target));
        if let Some(changes) = changes {
            let changed = self.changed(r, &frame, args[0], step, changes);
            cond = r.binary(BinOp::And, cond, changed);
        }
        let call = args.iter().map(|a| frame.get(*a)).collect();
        let body = r.bind_if(step, action, call, cond);
        let name = format!("{} (to a state)", self.program.actions[action.index()].name);
        self.add_action(name, params.len() as u32 + 1, frame, body)
    }

    /// An action `(self, args..)` of the spec's state that takes `action(self, args..)`'s
    /// steps that change what `changes` says, or else the state: `enabled` of it is TLA+'s
    /// `ENABLED <<A>>_vars`.
    fn action_moves(&mut self, r: &Refined, action: ActionId, changes: Option<FnId>) -> ActionId {
        let params: Vec<Ty> = {
            let a = &self.program.actions[action.index()];
            a.locals[..a.params as usize].iter().map(|l| l.ty).collect()
        };
        let mut frame = Frame::new(r);
        let args: Vec<LocalId> = params.iter().map(|ty| frame.add("arg", *ty)).collect();
        let step = frame.add("step", r.high);
        let cond = self.changed(r, &frame, args[0], step, changes);
        let call = args.iter().map(|a| frame.get(*a)).collect();
        let body = r.bind_if(step, action, call, cond);
        let name = format!("{} (a change)", self.program.actions[action.index()].name);
        self.add_action(name, params.len() as u32, frame, body)
    }

    /// Whether the step from `from` to `to` changes `changes(..)`, or else the state.
    fn changed(
        &self,
        r: &Refined,
        frame: &Frame,
        from: LocalId,
        to: LocalId,
        changes: Option<FnId>,
    ) -> ir::Expr {
        let (before, after) = (frame.get(from), frame.get(to));
        match changes {
            Some(view) => {
                let ret = self.program.fns[view.index()].ret;
                let before = r.expr(K::Call(view, vec![before]), ret);
                let after = r.expr(K::Call(view, vec![after]), ret);
                r.binary(BinOp::Ne, before, after)
            }
            None => r.binary(BinOp::Ne, before, after),
        }
    }

    fn add_fn(
        &mut self,
        r: &Refined,
        name: String,
        params: u32,
        frame: Frame,
        body: ir::Expr,
    ) -> FnId {
        let id = FnId(self.program.fns.len() as u32);
        self.program.fns.push(ir::Function {
            name,
            params,
            locals: frame.locals,
            ret: r.bool_ty,
            body,
            recursive: false,
            span: r.at,
        });
        id
    }

    fn add_action(&mut self, name: String, params: u32, frame: Frame, body: Step) -> ActionId {
        let id = ActionId(self.program.actions.len() as u32);
        let span = frame.at;
        self.program.actions.push(ir::Action { name, params, locals: frame.locals, body, span });
        id
    }
}
