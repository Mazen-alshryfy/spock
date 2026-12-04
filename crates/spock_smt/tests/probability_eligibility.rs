use spock_smt::{
    ProveOptions, ProveOutcome, SymbolicOptions, SymbolicOutcome, check_symbolic, prove,
};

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
fn rejects_probability_with_or_without_qualitative_properties() {
    let mut program = spock_types::load("roll.spock", SOURCE, None).unwrap();
    let refusal = |program: &spock_ir::Program, reason: &str, name: Option<&str>| {
        let proof = prove(program, &ProveOptions::default());
        let ProveOutcome::Error { message, span } = proof.outcome else {
            panic!("unexpected result: {proof:?}");
        };
        assert!(message.contains(reason), "{message}");
        if let Some(name) = name {
            assert!(
                message.contains("unchecked properties") && message.contains(name),
                "{message}"
            );
        }
        assert_eq!(proof.proved, 0);
        assert_eq!(span, Some(program.model.span));
        let sym = check_symbolic(program, &SymbolicOptions::default());
        assert!(
            matches!(sym.outcome, SymbolicOutcome::Error { message: got, .. } if got == message)
        );
        assert_eq!(sym.depth_checked, 0);
    };
    refusal(&program, "SMT does not support random models", Some("State::reach"));
    let next = program.model.next;
    program.model.next = spock_ir::ActionId(
        program.actions.iter().position(|a| a.name == "State::stay").unwrap() as u32,
    );
    refusal(&program, "needs an explicit random draw in next", Some("State::reach"));
    program.model.next = next;
    program.model.properties.clear();
    refusal(&program, "SMT does not support random models", None);
    program.model.init = program.model.next;
    refusal(&program, "belongs in next, not init", None);
}
