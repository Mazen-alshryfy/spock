//! Lower uniform draws and qualitative reachability without treating `any` as random.

use super::{Around, Body, Expr, ExprKind, Lowerer, R, err};
use spock_ir::{self as ir, ProbabilityOp, Temporal, Ty};
use spock_syntax::{Span, ast};

pub(super) fn operator(name: &str) -> Option<ProbabilityOp> {
    Some(match name {
        "almost_surely" => ProbabilityOp::AlmostSurely,
        "positively_all" => ProbabilityOp::PositivelyAll,
        "positively_exists" => ProbabilityOp::PositivelyExists,
        _ => return None,
    })
}

impl Lowerer<'_> {
    pub(super) fn random_step(
        &mut self,
        body: &mut Body,
        name: &ast::Ident,
        set: &Expr,
        outcome: &ast::Block,
        state: Ty,
    ) -> R<ir::Step> {
        let (domain, elem) = self.set_domain(body, set, None)?;
        body.enter();
        let local = body.bind(&name.text, elem, name.span);
        let outcome = self.block(body, outcome, Some(state));
        body.leave();
        Ok(ir::Step::Random { local, domain, outcome: outcome? })
    }

    pub(super) fn probability_property(
        &mut self,
        body: &mut Body,
        op: ProbabilityOp,
        args: &[ast::Arg],
        state: Ty,
        depth: u32,
        span: Span,
    ) -> R<Temporal> {
        let [arg] = args else {
            return err(span, "a probability property takes one `eventually(P)` argument");
        };
        let goal = match &arg.value.kind {
            ExprKind::Call { callee, args }
                if matches!(&callee.kind, ExprKind::Path(path)
                    if path.segments.len() == 1 && path.last().text == "eventually") =>
            {
                let [ast::Arg { name: None, value }] = args.as_slice() else {
                    return err(arg.value.span, "eventually(P) takes one state predicate");
                };
                value
            }
            _ => return err(arg.value.span, "a probability property needs `eventually(P)`"),
        };
        match self.temporal(body, goal, state, depth, Around::Operator)? {
            Temporal::State(f, args) if args.is_empty() => Ok(Temporal::Probability(op, f)),
            _ => err(goal.span, "probability reachability needs a closed predicate of one state"),
        }
    }
}

/// Probability assertions describe a scheduler and must not nest inside temporal/Boolean
/// operators. Inspect the lowered tree so aliases and blocks cannot hide a nested assertion.
pub(super) fn check_root(formula: &Temporal, span: Span) -> R<()> {
    if formula.subformulas().skip(1).any(|p| matches!(p, Temporal::Probability(..))) {
        return err(span, "a probability assertion must be the whole property");
    }
    Ok(())
}
