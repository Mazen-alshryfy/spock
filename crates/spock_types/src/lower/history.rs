//! Only a history predicate is valid as a monitor operand: not a step, future or path query.
use super::{R, err};
use spock_ir::{PastFormula as H, Temporal as T};
use spock_syntax::Span;

pub(super) enum Operator {
    Unary(fn(Box<H>) -> H),
    Since,
}

pub(super) fn operator(name: &str) -> Option<Operator> {
    Some(match name {
        "once" => Operator::Unary(H::Once),
        "historically" => Operator::Unary(H::Historically),
        "previously" => Operator::Unary(H::Previously),
        "weak_previously" => Operator::Unary(H::WeakPreviously),
        "prev_distinct" => Operator::Unary(H::PrevDistinct),
        "since" => Operator::Since,
        _ => return None,
    })
}

pub(super) fn predicate(t: T, span: Span) -> R<Box<H>> {
    let convert = |t| predicate(t, span);
    // Surface Boolean connectives are binary. Formula declarations can expand
    // in an operand position; check the expanded formula, not just its name.
    let fold = |ps: Vec<T>, op: fn(Box<H>, Box<H>) -> H| -> R<Box<H>> {
        let mut ps = ps.into_iter();
        let Some(p) = ps.next() else { return err(span, "expected a history predicate") };
        ps.try_fold(convert(p)?, |p, q| Ok(Box::new(op(p, convert(q)?))))
    };
    crate::grow_stack(|| {
        Ok(Box::new(match t {
            T::Past(p) => return Ok(p),
            T::State(f, args) if args.is_empty() => H::State(f),
            T::Not(p) => H::Not(convert(*p)?),
            T::And(ps) => return fold(ps, H::And),
            T::Or(ps) => return fold(ps, H::Or),
            T::Implies(p, q) => H::Implies(convert(*p)?, convert(*q)?),
            _ => {
                return err(
                    span,
                    "a history predicate takes only closed state predicates and past-time operators",
                );
            }
        }))
    })
}
