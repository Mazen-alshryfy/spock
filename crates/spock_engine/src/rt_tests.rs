//! The runtime against the interpreter: random values, every operation in both, the same
//! results.

use spock_eval::{
    Interp,
    ir::{Builtin, Program},
    value::{LazySet, Value},
};

use crate::{
    convert::{to_value, to_word},
    rt::{Heap, SetOp},
    store::Store,
    word::Word,
};

/// A small deterministic generator (xorshift), so a failure reproduces.
struct Gen(u64);

impl Gen {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn value(&mut self, depth: u32) -> Value {
        let leaf = depth == 0 || self.below(3) == 0;
        if leaf {
            return match self.below(4) {
                0 => Value::Bool(self.below(2) == 0),
                1 => Value::Int(self.below(7) as i64 - 3),
                2 => Value::str(["a", "b", "c"][self.below(3) as usize]),
                _ => Value::Model(["m1", "m2"][self.below(2) as usize]),
            };
        }
        match self.below(4) {
            0 => Value::set((0..self.below(4)).map(|_| self.value(depth - 1)).collect()),
            1 => Value::seq((0..self.below(4)).map(|_| self.value(depth - 1)).collect()),
            2 => {
                let mut fields: Vec<(&'static str, Value)> = Vec::new();
                for name in ["a", "b", "c"] {
                    if self.below(2) == 0 || fields.is_empty() && name == "c" {
                        fields.push((name, self.value(depth - 1)));
                    }
                }
                Value::record(fields)
            }
            _ => {
                // Keys 0..k: never 1..n, so a function, not a sequence.
                let k = self.below(3) + 1;
                Value::function(
                    (0..k).map(|i| (Value::Int(i as i64), self.value(depth - 1))).collect(),
                )
            }
        }
    }

    fn set(&mut self, depth: u32) -> Value {
        Value::set((0..self.below(5)).map(|_| self.value(depth)).collect())
    }
}

fn interp() -> &'static Interp {
    let program: &'static Program = Box::leak(Box::new(Program { vars: vec![], ops: vec![] }));
    Box::leak(Box::new(Interp::new(program)))
}

fn word(heap: &mut Heap, v: &Value) -> Word {
    to_word(heap, v).unwrap()
}

#[test]
fn values_round_trip_and_keep_their_order() {
    let store = Store::new(16, 1);
    let mut heap = Heap::new(store.writer(0));
    let mut g = Gen(0x9e37_79b9_7f4a_7c15);
    for _ in 0..3000 {
        let (a, b) = (g.value(3), g.value(3));
        let (wa, wb) = (word(&mut heap, &a), word(&mut heap, &b));
        assert_eq!(to_value(&store, wa), a);
        assert_eq!(heap.cmp(wa, wb), a.cmp(&b), "{a} vs {b}");
        assert_eq!(wa == wb, a == b, "{a} vs {b}");
    }
}

#[test]
fn set_algebra_matches() {
    let interp = interp();
    let store = Store::new(16, 1);
    let mut heap = Heap::new(store.writer(0));
    let mut g = Gen(0x2545_f491_4f6c_dd1d);
    for _ in 0..2000 {
        let (s, t) = (g.set(2), g.set(2));
        let (ws, wt) = (word(&mut heap, &s), word(&mut heap, &t));
        for (op, b) in [
            (SetOp::Cup, Builtin::Cup),
            (SetOp::Cap, Builtin::Cap),
            (SetOp::Minus, Builtin::SetMinus),
        ] {
            let expected = interp.apply_builtin(b, vec![s.clone(), t.clone()]).unwrap();
            let got = heap.set_op(op, ws, wt).unwrap();
            assert_eq!(to_value(&store, got), expected, "{s} {op:?} {t}");
        }
        let x = g.value(2);
        let wx = word(&mut heap, &x);
        assert_eq!(heap.contains(ws, wx).unwrap(), s.contains(&x).unwrap());
        assert_eq!(heap.subseteq(ws, wt).unwrap(), s.is_subset_of(&t).unwrap());
        let union =
            interp.apply_builtin(Builtin::BigUnion, vec![Value::set(vec![s.clone(), t.clone()])]);
        let wunion = heap.set(vec![ws, wt]);
        assert_eq!(to_value(&store, heap.big_union(wunion).unwrap()), union.unwrap());
    }
}

#[test]
fn functions_apply_and_update_alike() {
    let store = Store::new(16, 1);
    let mut heap = Heap::new(store.writer(0));
    let mut g = Gen(0x1234_5678_9abc_def1);
    let mut checked = 0;
    for _ in 0..4000 {
        let f = g.value(3);
        if !f.is_function() {
            continue;
        }
        checked += 1;
        let wf = word(&mut heap, &f);
        let keys: Vec<Value> = f.pairs().unwrap().into_iter().map(|(k, _)| k).collect();
        let x = if !keys.is_empty() && g.below(4) != 0 {
            keys[g.below(keys.len() as u64) as usize].clone()
        } else {
            g.value(1)
        };
        let (wx, v) = (word(&mut heap, &x), g.value(2));
        let wv = word(&mut heap, &v);
        assert_eq!(heap.in_domain(wf, wx), f.in_domain(&x), "{x} in DOMAIN {f}");
        match f.apply(&x) {
            Ok(y) => assert_eq!(to_value(&store, heap.apply(wf, wx).unwrap()), y),
            Err(_) => assert!(heap.apply(wf, wx).is_err()),
        }
        assert_eq!(to_value(&store, heap.except(wf, wx, wv).unwrap()), f.except(&x, v).unwrap());
        let domain = heap.domain(wf).unwrap();
        assert_eq!(
            to_value(&store, heap.normalize(domain).unwrap()),
            f.domain().unwrap().normalize().unwrap()
        );
    }
    assert!(checked > 500, "only {checked} functions generated");
}

#[test]
fn lazy_sets_enumerate_and_decide_membership_alike() {
    let store = Store::new(18, 1);
    let mut heap = Heap::new(store.writer(0));
    let mut g = Gen(0x0bad_cafe_f00d_d00d);
    for round in 0..400 {
        let (s, t) = (g.set(1), g.set(1));
        let lazies = [
            LazySet::Interval(g.below(4) as i64 - 1, g.below(4) as i64),
            LazySet::Subset(s.clone()),
            LazySet::Functions(s.clone(), t.clone()),
            LazySet::Records(vec![("a", s.clone()), ("b", t.clone())]),
            LazySet::Product(vec![s.clone(), t.clone()]),
            LazySet::Union(s.clone(), Value::lazy(LazySet::Nat)),
            LazySet::Difference(Value::lazy(LazySet::Int), t.clone()),
            LazySet::Seqs(s.clone()),
        ];
        for lazy in lazies {
            let v = Value::lazy(lazy);
            let w = word(&mut heap, &v);
            assert_eq!(heap.is_finite(w).unwrap(), v.is_finite_set().unwrap(), "{v}");
            if v.is_finite_set().unwrap() {
                let enumerated = v.clone().normalize().unwrap();
                assert_eq!(to_value(&store, heap.normalize(w).unwrap()), enumerated, "{v}");
                assert_eq!(heap.cardinality(w).unwrap(), v.cardinality().unwrap());
                if let Value::Set(elements) = &enumerated
                    && !elements.is_empty()
                {
                    let x = &elements[round % elements.len()];
                    let wx = word(&mut heap, x);
                    assert!(heap.contains(w, wx).unwrap(), "{x} in {v}");
                }
            }
            let x = g.value(2);
            let wx = word(&mut heap, &x);
            assert_eq!(heap.contains(w, wx).unwrap(), v.contains(&x).unwrap(), "{x} in {v}");
        }
    }
}

#[test]
fn integers_overflow_where_tlc_does() {
    let store = Store::new(8, 1);
    let heap = Heap::new(store.writer(0));
    use crate::rt::Arith;
    assert!(heap.arith(Arith::Plus, Word::int(i32::MAX), Word::int(1)).is_err());
    assert_eq!(heap.arith(Arith::Div, Word::int(-7), Word::int(2)).unwrap(), Word::int(-4));
    assert_eq!(heap.arith(Arith::Mod, Word::int(-7), Word::int(3)).unwrap(), Word::int(2));
    assert!(heap.arith(Arith::Div, Word::int(i32::MIN), Word::int(-1)).is_err());
}
