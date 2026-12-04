use spock_engine::Options;
use spock_gpu::{Backend, GpuCheckResult, GpuOptions, check_with_options, lower};

const SOURCE: &str = r#"
    const FACES: Set<Int> = {0, 1};
    struct State { face: Int }
    impl State {
        action init() -> State { State { face: 0 } }
        action next(self) -> State {
            random face in FACES { State { face: face } }
        }
        action stay(self) -> State { self }
        fn one(self) -> Bool { self.face == 1 }
        fn reach() -> Temporal { almost_surely(eventually(State::one)) }
    }
    model roll { init = State::init; next = State::next; properties = [State::reach]; }
"#;

#[test]
fn declines_random_models_before_seed_and_when_lowering_directly() {
    let mut program = spock_types::load("roll.spock", SOURCE, None).unwrap();
    let refusal = |program: &spock_ir::Program, reason: &str| {
        let result = check_with_options(
            program,
            &Options::default(),
            GpuOptions { skip_liveness: true },
            Backend::PackedCpu,
        )
        .unwrap();
        assert!(matches!(result, GpuCheckResult::Ineligible(why) if why.reason.contains(reason)));
        let Err(why) = lower::lower(program, &[], &[], 8, 3, true) else {
            panic!("packed lowering admitted a random model");
        };
        assert!(why.reason.contains(reason), "{why:?}");
    };
    refusal(&program, "require the CPU probability check");
    let next = program.model.next;
    program.model.next = spock_ir::ActionId(
        program.actions.iter().position(|a| a.name == "State::stay").unwrap() as u32,
    );
    refusal(&program, "needs an explicit random draw in next");
    program.model.next = next;
    program.model.properties.clear();
    refusal(&program, "require the CPU probability check");
    program.model.init = program.model.next;
    refusal(&program, "belongs in next, not init");
}
