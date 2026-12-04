//! Calls to functions. A function's body has registers, loops and builders of its own, which
//! a call to the function while it runs, a recursive call, keeps for the call it interrupts.
//! Each check here holds by its definition, so a model whose invariant states them all
//! checks as Ok, and one wrong answer is a violation of it.

mod common;

use spock_engine::Outcome;

use common::{check_both, load};

/// The state counts `n` up to 6, and the invariant checks each function on `n`.
const CALLS: &str = "
// `n` is read after the recursive call returns.
fn sum(n: Int) -> Int { if n == 0 { 0 } else { n + sum(n - 1) } }

// A loop and a builder are open across the recursive calls, whose sets aren't the start of
// the caller's: {n, .., 2n - 1}.
fn above(n: Int) -> Set<Int> { { above(k).len() + n for k in 0..n } }

// Each calls the other, and reads `n` after it returns.
fn ev(n: Int) -> Int { if n == 0 { 0 } else { n + od(n - 1) } }
fn od(n: Int) -> Int { if n == 0 { 0 } else { 2 * n + ev(n - 1) } }

// A function called in another's loop, with a loop of its own: {0, .., n - 1}.
fn upto(n: Int) -> Set<Int> { { k for k in 0..n } }
fn sizes(n: Int) -> Set<Int> { { upto(k).len() for k in 0..n } }

struct State { n: Int }

impl State {
    action init() -> State { State { n: 0 } }

    action next(self) -> State {
        require self.n < 6;
        Self { ..self, n: self.n + 1 }
    }

    fn holds(self) -> Bool {
        let n = self.n;
        2 * sum(n) == n * (n + 1)
            && above(n) == { n + k for k in 0..n }
            && ev(n) == [0, 1, 4, 8, 14, 21, 30][n]
            && sizes(n) == upto(n)
    }
}

model m { init = State::init; next = State::next; invariants = [State::holds]; deadlock = false; }
";

#[test]
fn a_recursive_call_keeps_the_values_of_the_call_it_interrupts() {
    let report = check_both(&load(CALLS, "m"));
    assert_eq!(report.outcome, Outcome::Ok);
    // n is 0 to 6, a state each, in a chain.
    assert_eq!((report.distinct, report.depth), (7, 7));
}

#[test]
fn a_deep_chain_of_non_recursive_calls_falls_back_to_subroutine_calls() {
    // P2-BB: a chain of 300 distinct non-recursive functions exceeds MAX_INLINED (256 natively,
    // 16 in wasm). Past the cap, calls emit CallFn instead of erroring or overflowing the
    // compiler's stack — covering plain values, State arguments, constants, and `enabled`.
    let n = 300usize;
    let mut src = String::new();
    for i in 0..n - 1 {
        src.push_str(&format!(
            "fn f{i}(v: Int) -> Int {{ f{}(v + 1) }}
",
            i + 1
        ));
    }
    src.push_str(&format!(
        "fn f{}(v: Int) -> Int {{ v + 1 }}
",
        n - 1
    ));
    for i in 0..n - 1 {
        src.push_str(&format!(
            "fn s{i}(st: State) -> Int {{ s{}(st) }}
",
            i + 1
        ));
    }
    src.push_str(&format!(
        "fn s{}(st: State) -> Int {{ if enabled(State::next(st)) {{ st.n + 1 }} else {{ st.n }} }}
",
        n - 1
    ));
    src.push_str(
        "const K: Int;
        struct State { n: 0..=2 }
        impl State {
            action init() -> State { State { n: 0 } }
            action next(self) -> State { require self.n < 2; Self { n: self.n + 1 } }
            fn holds(self) -> Bool {
                K == 300
                    && f0(self.n) == self.n + 300
                    && s0(self) == (if self.n < 2 { self.n + 1 } else { self.n })
            }
        }
        model m { const K = f0(0); init = State::init; next = State::next; invariants = [State::holds]; deadlock = false; }
        ",
    );
    let report = check_both(&load(&src, "m"));
    assert_eq!(report.outcome, Outcome::Ok);
    assert_eq!((report.distinct, report.depth), (3, 3));
}
