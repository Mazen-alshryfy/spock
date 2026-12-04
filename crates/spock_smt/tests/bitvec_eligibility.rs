use spock_smt::{
    ProveOptions, ProveOutcome, SymbolicOptions, SymbolicOutcome, check_symbolic, prove,
};

use spock_ir::{
    ExprKind, Type,
    bitvec::{BitVec, BitVecType, IntWidth, Signedness},
};

const ORDINARY: &str = r#"
    struct State { ok: Bool }
    impl State {
        action init() -> State { State { ok: true } }
        action next(self) -> State { self }
        fn safe(self) -> Bool { self.ok }
    }
    model base {
        init = State::init;
        next = State::next;
        invariants = [State::safe];
    }
"#;

const U8: BitVecType = BitVecType { width: IntWidth::W8, signedness: Signedness::Unsigned };

#[test]
fn fixed_width_refuses_before_epr_or_external_solver() {
    let ordinary = spock_types::load("base.spock", ORDINARY, None).unwrap();
    let options = ProveOptions::default();
    assert!(matches!(prove(&ordinary, &options).outcome, ProveOutcome::Proved));
    let refusal = |p: &spock_ir::Program| {
        let report = prove(p, &options);
        assert!(matches!(report.outcome, ProveOutcome::Error { message, span }
            if message.contains("fixed-width integers") && span == Some(p.model.span)));
        assert_eq!(report.proved, 0);
        let report = check_symbolic(p, &SymbolicOptions::default());
        assert!(matches!(report.outcome, SymbolicOutcome::Error { message, span, .. }
            if message.contains("fixed-width integers") && span == Some(p.model.span)));
        assert_eq!(report.depth_checked, 0);
    };
    let mut malformed = ordinary.clone();
    malformed.fns[malformed.model.invariants[0].index()].body.kind =
        ExprKind::BitVec(BitVec::from_int(U8, 42).unwrap());
    refusal(&malformed);

    let mut typed = ordinary;
    typed.tys.push(Type::BitVec(U8));
    assert!(typed.validate().is_ok());
    refusal(&typed);
}
