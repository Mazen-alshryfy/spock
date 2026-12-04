//! Typed fixed-width integer operations. No widening or implicit conversion to `Int`.

use super::{BinaryOp, Lowerer, R, Span, err};
use spock_ir::{self as ir, Ty, Type, bitvec::*};
use spock_syntax::ast;

pub(super) fn literal(raw: &str, span: Span) -> R<BitVec> {
    raw.parse::<BitVec>().map_err(|why| spock_syntax::Diagnostic::new(span, why.to_string()))
}

pub(super) fn binary(op: BinaryOp) -> Option<(BvOp, bool)> {
    use ArithMode::Checked;
    let arithmetic = |op| BvOp::Arith(op, Checked);
    let bits = BvOp::Bits;
    let result = match op {
        BinaryOp::Add => arithmetic(ArithOp::Add),
        BinaryOp::Sub => arithmetic(ArithOp::Sub),
        BinaryOp::Mul => arithmetic(ArithOp::Mul),
        BinaryOp::Div => BvOp::DivRem(DivRemOp::Div),
        BinaryOp::Rem => BvOp::DivRem(DivRemOp::Rem),
        BinaryOp::Intersect => bits(BitOp::And),
        BinaryOp::Union => bits(BitOp::Or),
        BinaryOp::Xor => bits(BitOp::Xor),
        BinaryOp::Shl => bits(BitOp::Shl),
        BinaryOp::Shr => bits(BitOp::Shr),
        BinaryOp::Lt => return Some((BvOp::Lt, true)),
        BinaryOp::Le => return Some((BvOp::Le, true)),
        BinaryOp::Gt => return Some((BvOp::Gt, true)),
        BinaryOp::Ge => return Some((BvOp::Ge, true)),
        _ => return None,
    };
    Some((result, false))
}

fn modifier(name: &str) -> Option<BvOp> {
    let (mode, name) = if let Some(name) = name.strip_prefix("wrapping_") {
        (ArithMode::Wrapping, name)
    } else {
        (ArithMode::Saturating, name.strip_prefix("saturating_")?)
    };
    Some(match name {
        "add" => BvOp::Arith(ArithOp::Add, mode),
        "sub" => BvOp::Arith(ArithOp::Sub, mode),
        "mul" => BvOp::Arith(ArithOp::Mul, mode),
        "shl" if mode == ArithMode::Wrapping => BvOp::Bits(BitOp::WrappingShl),
        "shr" if mode == ArithMode::Wrapping => BvOp::Bits(BitOp::WrappingShr),
        _ => return None,
    })
}

impl Lowerer<'_> {
    pub(super) fn bv(&self, op: BvOp, args: Vec<ir::Expr>, result: Ty, span: Span) -> ir::Expr {
        self.mk(ir::ExprKind::Builtin(ir::Builtin::BitVec(op), args), result, span)
    }

    /// Receiver dispatch precedes the contextual method names. User-defined methods on
    /// structs, variants and other existing types don't enter this code.
    pub(super) fn bitvec_method(
        &mut self,
        recv: Ty,
        method: &ast::Ident,
    ) -> R<Option<(BvOp, Ty, Option<Ty>)>> {
        let fixed = matches!(self.program.ty(recv), Type::BitVec(_));
        if !fixed && !self.is_int(recv) {
            return Ok(None);
        }
        let name = method.text.as_str();
        let cast = name.strip_prefix("to_").and_then(|name| name.parse::<BitVecType>().ok());
        let (op, result, rhs) = if let Some(ty) = cast {
            (BvOp::Cast(ty), self.intern(Type::BitVec(ty)), None)
        } else if fixed && name == "to_int" {
            (BvOp::ToInt, self.int_ty(), None)
        } else if let Some(op) = fixed.then(|| modifier(name)).flatten() {
            (op, recv, Some(recv))
        } else if fixed {
            return err(method.span, format!("{} has no method {name}", self.show(recv)));
        } else {
            return Ok(None);
        };
        Ok(Some((op, result, rhs)))
    }
}
