use spock_syntax::{ast::ExprKind, parse_expr};

#[test]
fn random_draw_binds_one_name_and_keeps_its_domain_and_outcome() {
    let e = parse_expr("random x in 1..=6 { State { roll: x } }").unwrap();
    let ExprKind::Random { name, set, outcome } = &e.kind else { panic!("expected a draw") };
    assert_eq!(name.text, "x");
    assert!(matches!(set.kind, ExprKind::Range { inclusive: true, .. }));
    assert!(matches!(outcome.tail.kind, ExprKind::Struct { .. }));
}

#[test]
fn random_is_contextual() {
    assert!(matches!(parse_expr("random").unwrap().kind, ExprKind::Path(_)));
    assert!(matches!(parse_expr("random(x)").unwrap().kind, ExprKind::Call { .. }));
    assert!(matches!(parse_expr("random in draws").unwrap().kind, ExprKind::Binary { .. }));
    assert!(matches!(parse_expr("random { x: 1 }").unwrap().kind, ExprKind::Struct { .. }));
}
