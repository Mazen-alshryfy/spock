//! Membership and map lookups, which machine code does itself for a constant set, a set or a
//! map of a few entries, and through the runtime otherwise (RFD0004, slice 5). Each check
//! here holds by its definition, so a model whose invariant states them all checks as Ok,
//! and one wrong answer is a violation of it.

mod common;

use spock_engine::Outcome;

use common::{check_both, load};

/// The state grows a set of `n` integers, a set of `n` pairs and a map of `n + 1` pairs, one
/// step at a time up to 40, past the 32 entries machine code scans.
const GROWING: &str = "
type Pc = | Idle | Waiting | Critical | Done
type Msg = | Ping | Pong(Int)

// A bit mask: 61 - -2 is under 64.
const NEAR: Set<Int> = {-2, 0, 5, 61};
// Too far apart for a mask: compared one by one.
const FAR: Set<Int> = {0, 64};
const SOME_PCS: Set<Pc> = {Idle, Critical};
const PAIRS: Set<(Int, Int)> = {(1, 2), (3, 4)};
// A constructor without a payload and one with: not a mask.
const MSGS: Set<Msg> = {Ping, Pong(1)};
const NONE: Set<Int> = { x for x in {1} if x > 1 };

struct State { n: Int, s: Set<Int>, t: Set<(Int, Int)>, m: Map<Int, Int> }

impl State {
    action init() -> State { State { n: 0, s: {}, t: {}, m: {-1 -> -2} } }

    action next(self) -> State {
        require self.n < 40;
        Self {
            ..self,
            n: self.n + 1,
            s: self.s | {self.n},
            t: self.t | {(self.n, self.n)},
            m: self.m.update(self.n, 2 * self.n),
        }
    }

    fn holds(self) -> Bool {
        all x in -3..46 {
            ((x in self.s) == (0 <= x && x < self.n))
                && (((x, x) in self.t) == (0 <= x && x < self.n))
                && !((x, x + 1) in self.t)
                && (self.m.contains_key(x) == (-1 <= x && x < self.n))
                && (!self.m.contains_key(x) || self.m[x] == 2 * x)
                && ((x in NEAR) == (x == -2 || x == 0 || x == 5 || x == 61))
                && ((x in FAR) == (x == 0 || x == 64))
                && (((x, x + 1) in PAIRS) == (x == 1 || x == 3))
                && !(x in NONE)
                && ((Pong(x) in MSGS) == (x == 1))
        } && all p: Pc { (p in SOME_PCS) == (p == Idle || p == Critical) } && Ping in MSGS
    }
}

model m { init = State::init; next = State::next; invariants = [State::holds]; deadlock = false; }
";

#[test]
fn members_and_keys_are_found_in_sets_and_maps_of_every_size() {
    let report = check_both(&load(GROWING, "m"));
    assert_eq!(report.outcome, Outcome::Ok);
    // n is 0 to 40, a state each, in a chain.
    assert_eq!((report.distinct, report.depth), (41, 41));
}

#[test]
fn a_missing_key_is_an_error_in_a_map_of_a_few_pairs_and_of_many() {
    for n in [3, 39] {
        let source = GROWING.replace(
            "invariants = [State::holds]",
            "invariants = [State::missing]",
        )
        .replace(
            "    fn holds(self) -> Bool {",
            &format!("    fn missing(self) -> Bool {{ self.n < {n} || self.m[{n} + 5] == 0 }}\n    fn holds(self) -> Bool {{"),
        );
        let report = check_both(&load(&source, "m"));
        let Outcome::Error { message, .. } = &report.outcome else {
            panic!("not an error with {n}: {:?}", report.outcome)
        };
        assert!(message.contains("the key isn't in the map"), "{message}");
    }
}
