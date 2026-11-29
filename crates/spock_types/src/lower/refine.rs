//! Refinement (RFD0005): `refines = [s via f]` lowered to what the IR has. Whether one of
//! `s`'s actions steps from `x` to `y` is `enabled` of an action that takes the action's
//! step and requires that it reach `y` (`make.rs`). The steps' check is then a step property,
//! and the initial states' and the fairness's are temporal properties. A fairness that a
//! model's property states is the same formula, read through no mapping.

use spock_ir::{self as ir, ActionId, BinOp, ExprKind as K, FnId, LocalId, Temporal, Ty, UnOp};
use spock_syntax::ast;

use super::make::{Frame, Make, Taken};
use super::{Callable, Lowerer, R, err};

/// A refinement being lowered, or the model's own behavior, for a fairness its property
/// states.
struct Refined {
    /// `refines consensus::main via State::as_consensus`, or `fairness`.
    name: String,
    /// The function from the model's states to the spec's, or none: the model's states.
    map: Option<FnId>,
    /// The model's state type, and the spec's.
    low: Ty,
    high: Ty,
    /// At the span where `refines` names it: everything made for it.
    make: Make,
}

impl Refined {
    /// `f(state)`: the spec's state.
    fn mapped(&self, state: ir::Expr) -> ir::Expr {
        match self.map {
            Some(map) => self.make.expr(K::Call(map, vec![state]), self.high),
            None => state,
        }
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
            map: Some(map),
            low: state,
            high,
            make: Make { bool_ty: self.bool_ty(), at: self.sp(r.span) },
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
            let formula = self.fairness_formula(&refined, f);
            m.properties.push(ir::Property {
                name,
                locals: f.locals.clone(),
                formula,
                span: refined.make.at,
            });
        }
        Ok(())
    }

    /// The spec's action, with its parameters: the spec's actions are defined by now.
    fn spec_action(&self, r: &Refined, action: ActionId) -> Taken {
        let a = &self.program.actions[action.index()];
        let params = a.locals[..a.params as usize].iter().map(|l| l.ty).collect();
        Taken { action, params, state: r.high }
    }

    /// `f(self) == f(next) || enabled(next_to(f(self), f(next)))`: each step leaves the
    /// mapped state unchanged or is a step of the spec's next-state relation.
    fn refined_steps(&mut self, r: &Refined, next: ActionId) -> FnId {
        let next = self.spec_action(r, next);
        let to = self.action_to(r.make, &next, None);
        let mut frame = Frame::new(r.make);
        let (x, y) = (frame.add("self", r.low), frame.add("next", r.low));
        let (fx, fy) = (frame.add("mapped", r.high), frame.add("mapped_next", r.high));
        let unchanged = r.make.binary(BinOp::Eq, frame.get(fx), frame.get(fy));
        let steps = r.make.bool(K::Enabled(to, vec![frame.get(fx), frame.get(fy)]));
        let body = r.make.binary(BinOp::Or, unchanged, steps);
        let body = r.make.let_in(fy, r.mapped(frame.get(y)), body);
        let body = r.make.let_in(fx, r.mapped(frame.get(x)), body);
        self.add_fn(r.make, r.name.clone(), 2, frame, body)
    }

    /// `enabled(init_to(f(self)))`, a state predicate, which holds of a behavior when it holds
    /// of its first state: each initial state maps to an initial state of the spec.
    fn refined_init(&mut self, r: &Refined, init: ActionId) -> ir::Property {
        let init = self.spec_action(r, init);
        let to = self.action_to(r.make, &init, None);
        let mut frame = Frame::new(r.make);
        let x = frame.add("self", r.low);
        let body = r.make.bool(K::Enabled(to, vec![r.mapped(frame.get(x))]));
        let check = self.add_fn(r.make, format!("{} (initial states)", r.name), 1, frame, body);
        ir::Property {
            name: format!("{}: initial states", r.name),
            locals: Vec::new(),
            formula: Temporal::State(check, Vec::new()),
            span: r.make.at,
        }
    }

    /// A fairness written in a model's property, as TLA+ allows `WF_vars(A)` there: each
    /// condition is what a refinement's is, of the model's own behavior.
    pub(super) fn fairness_property(
        &mut self,
        fairness: &[ir::Fairness],
        state: Ty,
        at: ir::Span,
    ) -> Temporal {
        let itself = Refined {
            name: "fairness".to_owned(),
            map: None,
            low: state,
            high: state,
            make: Make { bool_ty: self.bool_ty(), at },
        };
        let mut formulas: Vec<Temporal> =
            fairness.iter().map(|f| self.fairness_formula(&itself, f)).collect();
        match formulas.len() {
            1 => formulas.remove(0),
            _ => Temporal::And(formulas),
        }
    }

    /// One of the spec's fairness conditions, of the mapped behavior. `weakly_fair(a)` is
    /// `always(eventually(!enabled <a>)) || always(eventually(<a>))` and `strongly_fair(a)` is
    /// `eventually(always(!enabled <a>)) || always(eventually(<a>))`, where `<a>` is a step of
    /// `a` that changes what the fairness says it must change, read through the mapping.
    fn fairness_formula(&mut self, r: &Refined, f: &ir::Fairness) -> Temporal {
        let taken = self.spec_action(r, f.action);
        let action_name = self.program.actions[f.action.index()].name.clone();
        // The action's parameters after `self`, which the fairness's arguments give.
        let params = taken.params[1..].to_vec();
        let moves = self.action_moves(r.make, &taken, f.changes);
        let to = self.action_to(r.make, &taken, Some(f.changes));
        let kind = if f.strong { "strongly_fair" } else { "weakly_fair" };
        // `!enabled <a>`, of a state and the arguments.
        let disabled = {
            let mut frame = Frame::new(r.make);
            let x = frame.add("self", r.low);
            let args: Vec<LocalId> = params.iter().map(|ty| frame.add("arg", *ty)).collect();
            let fx = frame.add("mapped", r.high);
            let mut call = vec![frame.get(fx)];
            call.extend(args.iter().map(|a| frame.get(*a)));
            let enabled = r.make.bool(K::Enabled(moves, call));
            let body = r.make.let_in(
                fx,
                r.mapped(frame.get(x)),
                r.make.bool(K::Unary(UnOp::Not, Box::new(enabled))),
            );
            let name = format!("{} ({kind} {action_name}, disabled)", r.name);
            self.add_fn(r.make, name, 1 + params.len() as u32, frame, body)
        };
        // `<a>`, of a step and the arguments.
        let taken = {
            let mut frame = Frame::new(r.make);
            let (x, y) = (frame.add("self", r.low), frame.add("next", r.low));
            let args: Vec<LocalId> = params.iter().map(|ty| frame.add("arg", *ty)).collect();
            let (fx, fy) = (frame.add("mapped", r.high), frame.add("mapped_next", r.high));
            let mut call = vec![frame.get(fx)];
            call.extend(args.iter().map(|a| frame.get(*a)));
            call.push(frame.get(fy));
            let body = r.make.bool(K::Enabled(to, call));
            let body = r.make.let_in(fy, r.mapped(frame.get(y)), body);
            let body = r.make.let_in(fx, r.mapped(frame.get(x)), body);
            let name = format!("{} ({kind} {action_name}, taken)", r.name);
            self.add_fn(r.make, name, 2 + params.len() as u32, frame, body)
        };
        let always = |t: Temporal| Temporal::Always(Box::new(t));
        let eventually = |t: Temporal| Temporal::Eventually(Box::new(t));
        let disabled = Temporal::State(disabled, f.args.clone());
        let taken = always(eventually(Temporal::Step(taken, f.args.clone())));
        let disabled =
            if f.strong { eventually(always(disabled)) } else { always(eventually(disabled)) };
        f.binders
            .iter()
            .rev()
            .fold(Temporal::Or(vec![disabled, taken]), |inner, (local, domain)| {
                Temporal::All(*local, domain.clone(), Box::new(inner))
            })
    }
}
