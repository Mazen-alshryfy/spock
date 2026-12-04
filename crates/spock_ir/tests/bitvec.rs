use spock_ir::bitvec::{ArithMode, ArithOp, BvOp};
use spock_ir::{Builtin, Expr, ExprKind, Pattern, Program, Span, Ty, Type};

fn lit(p: &mut Program, text: &str) -> Expr {
    let n = text.parse::<spock_ir::bitvec::BitVec>().unwrap();
    Expr { kind: ExprKind::BitVec(n), ty: p.intern(Type::BitVec(n.ty())), span: Span::default() }
}

#[test]
fn operation_signatures_do_not_use_implicit_width_or_signedness_conversion() {
    let mut p = Program::default();
    let byte = lit(&mut p, "1u8");
    let signed = lit(&mut p, "-1i8");
    let wide = lit(&mut p, "18446744073709551615u64");
    let add = BvOp::Arith(ArithOp::Add, ArithMode::Checked);
    assert_eq!(add.check_types(&p, &[byte.clone(), byte.clone()], byte.ty), Ok(()));
    for rhs in [signed, wide] {
        assert!(add.check_types(&p, &[byte.clone(), rhs], byte.ty).is_err());
    }
    let b = p.intern(Type::Bool);
    assert!(add.check_types(&p, &[byte.clone(), byte.clone()], b).is_err());
    assert!(BvOp::Lt.check_types(&p, &[byte.clone(), byte.clone()], byte.ty).is_err());
    assert!(BvOp::Lt.check_types(&p, &[byte.clone(), byte.clone()], b).is_ok());
    assert!(BvOp::ToInt.check_types(&p, &[], Ty(u32::MAX)).is_err());
}

#[test]
fn backends_detect_even_fixed_width_nodes_with_no_type_table_entry() {
    use spock_ir::{Const, Local};
    let mut p = Program::default();
    let int = p.intern(Type::Int);
    let n = "255u8".parse().unwrap();
    let make = |kind| Expr { kind, ty: int, span: Span::default() };
    let add_const = |p: &mut Program, expr| {
        p.consts.push(Const {
            name: "c".into(),
            ty: int,
            locals: Vec::<Local>::new(),
            value: Some(expr),
            span: Span::default(),
        });
    };
    assert!(!p.uses_bitvec());
    add_const(&mut p, make(ExprKind::Builtin(Builtin::BitVec(BvOp::Neg), vec![])));
    assert!(p.uses_bitvec());
    p.consts.clear();
    add_const(
        &mut p,
        make(ExprKind::Match {
            scrutinee: Box::new(make(ExprKind::Int(2))),
            arms: vec![(Pattern::BitVec(n), make(ExprKind::Int(0)))],
        }),
    );
    assert!(p.uses_bitvec());
}
