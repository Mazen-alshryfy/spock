use spock_engine::Options;
use spock_gpu::{Backend, GpuCheckResult, GpuOptions, check_with_options, lower};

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
fn fixed_width_always_falls_back_even_in_safety_only_mode() {
    let ordinary = spock_types::load("base.spock", ORDINARY, None).unwrap();
    let gpu_opts = GpuOptions { skip_liveness: true };
    let check = |p: &spock_ir::Program| {
        check_with_options(p, &Options::default(), gpu_opts, Backend::PackedCpu).unwrap()
    };
    assert!(matches!(check(&ordinary), GpuCheckResult::Checked { .. }));
    let refusal = |p: &spock_ir::Program| {
        assert!(
            matches!(check(p), GpuCheckResult::Ineligible(why) if why.reason.contains("fixed-width integers"))
        );
        let Err(why) = lower::lower(p, &[], &[], 8, 3, true) else {
            panic!("packed lowering admitted fixed-width IR");
        };
        assert!(why.reason.contains("fixed-width integers"), "{why:?}");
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
