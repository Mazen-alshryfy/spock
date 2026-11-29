//! Words to the interpreter's values and back. Constants are evaluated by the interpreter
//! and turned into words when the model is compiled; traces are turned back into values to
//! print them; and what the compiler doesn't compile yet is evaluated by the interpreter.

use std::{
    collections::HashMap,
    hash::{BuildHasherDefault, Hasher},
    sync::Arc,
};

use spock_eval::{
    EvalError,
    value::{LazySet, Value},
};

use crate::{
    rt::{Heap, Result},
    store::{Kind, Store},
    word::{Tag, Word},
};

/// The value `w` is. Sets come out in the interpreter's order, which is the words' order.
pub(crate) fn to_value(store: &Store, w: Word) -> Value {
    value_with(store, w, &mut |w| to_value(store, w))
}

/// The value `w` is, with `inner` turning the words inside it into values.
fn value_with(store: &Store, w: Word, inner: &mut dyn FnMut(Word) -> Value) -> Value {
    fn all(inner: &mut dyn FnMut(Word) -> Value, words: &[Word]) -> Vec<Value> {
        words.iter().map(|w| inner(*w)).collect()
    }
    match w.tag() {
        Tag::Bool => Value::Bool(w == Word::TRUE),
        Tag::Int => Value::Int(i64::from(w.as_int().unwrap())),
        Tag::Str => Value::Str(text(w)),
        Tag::Model => Value::Model(text(w)),
        Tag::Set => Value::Set(all(inner, store.words(w)).into()),
        Tag::Seq => Value::Seq(all(inner, store.words(w)).into()),
        Tag::Record => Value::Record(
            store.words(w).as_chunks::<2>().0.iter().map(|p| (text(p[0]), inner(p[1]))).collect(),
        ),
        Tag::Fcn => Value::Fcn(
            store.words(w).as_chunks::<2>().0.iter().map(|p| (inner(p[0]), inner(p[1]))).collect(),
        ),
        Tag::Lazy => {
            let (kind, p) = store.get(w);
            let mut v = |i: usize| inner(p[i]);
            Value::lazy(match kind {
                Kind::Interval => LazySet::Interval(
                    i64::from(p[0].as_int().unwrap()),
                    i64::from(p[1].as_int().unwrap()),
                ),
                Kind::Subset => LazySet::Subset(v(0)),
                Kind::Functions => LazySet::Functions(v(0), v(1)),
                Kind::Records => LazySet::Records(
                    p.as_chunks::<2>().0.iter().map(|f| (text(f[0]), inner(f[1]))).collect(),
                ),
                Kind::Product => LazySet::Product(all(inner, p)),
                Kind::Seqs => LazySet::Seqs(v(0)),
                Kind::Union => LazySet::Union(v(0), v(1)),
                Kind::Intersection => LazySet::Intersection(v(0), v(1)),
                Kind::Difference => LazySet::Difference(v(0), v(1)),
                Kind::Nat => LazySet::Nat,
                Kind::Int => LazySet::Int,
                Kind::Strings => LazySet::Strings,
                Kind::Set | Kind::Seq | Kind::Record | Kind::Fcn => unreachable!("not lazy"),
            })
        }
    }
}

fn int(n: i64) -> Result<Word> {
    i32::try_from(n).map(Word::int).map_err(|_| {
        EvalError::new(format!("integer overflow: {n} doesn't fit TLC's 32-bit integers"))
    })
}

/// The word for `v`.
pub(crate) fn to_word(heap: &mut Heap, v: &Value) -> Result<Word> {
    word_with(heap, v, &mut |heap, v| to_word(heap, v))
}

type Inner<'a, 'h, 's> = &'a mut dyn FnMut(&mut Heap<'s>, &Value) -> Result<Word>;

/// The word for `v`, with `inner` turning the values inside it into words.
fn word_with<'s>(heap: &mut Heap<'s>, v: &Value, inner: Inner<'_, '_, 's>) -> Result<Word> {
    Ok(match v {
        Value::Bool(b) => Word::bool(*b),
        Value::Int(n) => int(*n)?,
        Value::Str(s) => Word::str(s),
        Value::Model(m) => Word::model(m),
        Value::Set(elements) => {
            let words = elements.iter().map(|e| inner(heap, e)).collect::<Result<Vec<_>>>()?;
            heap.set(words)
        }
        Value::Seq(elements) => {
            let words = elements.iter().map(|e| inner(heap, e)).collect::<Result<Vec<_>>>()?;
            heap.seq(&words)
        }
        Value::Record(fields) => {
            let mut pairs = Vec::with_capacity(fields.len());
            for (name, value) in fields.iter() {
                pairs.push((Word::str(name), inner(heap, value)?));
            }
            heap.function(pairs)
        }
        Value::Fcn(pairs) => {
            let mut words = Vec::with_capacity(pairs.len());
            for (k, value) in pairs.iter() {
                words.push((inner(heap, k)?, inner(heap, value)?));
            }
            heap.function(words)
        }
        Value::Lazy(set) => {
            let mut w = |v: &Value| inner(heap, v);
            let (kind, params): (Kind, Vec<Word>) = match &**set {
                LazySet::Interval(a, b) => (Kind::Interval, vec![int(*a)?, int(*b)?]),
                LazySet::Subset(s) => (Kind::Subset, vec![w(s)?]),
                LazySet::Functions(s, t) => (Kind::Functions, vec![w(s)?, w(t)?]),
                LazySet::Records(fields) => {
                    let mut params = Vec::with_capacity(2 * fields.len());
                    for (name, s) in fields {
                        params.push(Word::str(name));
                        params.push(w(s)?);
                    }
                    (Kind::Records, params)
                }
                LazySet::Product(sets) => {
                    (Kind::Product, sets.iter().map(&mut w).collect::<Result<Vec<_>>>()?)
                }
                LazySet::Seqs(s) => (Kind::Seqs, vec![w(s)?]),
                LazySet::Union(s, t) => (Kind::Union, vec![w(s)?, w(t)?]),
                LazySet::Intersection(s, t) => (Kind::Intersection, vec![w(s)?, w(t)?]),
                LazySet::Difference(s, t) => (Kind::Difference, vec![w(s)?, w(t)?]),
                LazySet::Nat => (Kind::Nat, vec![]),
                LazySet::Int => (Kind::Int, vec![]),
                LazySet::Strings => (Kind::Strings, vec![]),
            };
            heap.lazy(kind, &params)
        }
    })
}

/// A string's or model value's text. Words hold text `intern` returned, so it is the
/// interpreter's own string, and comparing it by address works as for any interned one.
fn text(w: Word) -> &'static str {
    w.as_text().expect("a string or a model value")
}

/// The conversions a worker's leaves repeat, remembered: the current state, a constant, a
/// cached argument, or a set a recursive operator returns and gets back, is converted once.
/// A compound word always names the same value; a value kept here keeps its address, so its
/// address and kind name it until it is forgotten.
#[derive(Default)]
pub(crate) struct Bridge {
    values: HashMap<Word, Value, BuildHasherDefault<WordHasher>>,
    words: HashMap<(u8, usize), (Value, Word), BuildHasherDefault<WordHasher>>,
}

/// How many conversions a bridge remembers before it forgets them all.
const BRIDGE_LIMIT: usize = 1 << 16;

impl Bridge {
    pub(crate) fn value(&mut self, store: &Store, w: Word) -> Value {
        if !w.is_compound() {
            return to_value(store, w);
        }
        if let Some(v) = self.values.get(&w) {
            return v.clone();
        }
        let v = value_with(store, w, &mut |w| self.value(store, w));
        self.remember(&v, w);
        v
    }

    pub(crate) fn word(&mut self, heap: &mut Heap<'_>, v: &Value) -> Result<Word> {
        let Some(at) = address(v) else {
            return to_word(heap, v);
        };
        if let Some((_, w)) = self.words.get(&at) {
            return Ok(*w);
        }
        let w = word_with(heap, v, &mut |heap, v| self.word(heap, v))?;
        self.remember(v, w);
        Ok(w)
    }

    fn remember(&mut self, v: &Value, w: Word) {
        if self.values.len() >= BRIDGE_LIMIT || self.words.len() >= BRIDGE_LIMIT {
            self.values.clear();
            self.words.clear();
        }
        self.values.insert(w, v.clone());
        if let Some(at) = address(v) {
            self.words.insert(at, (v.clone(), w));
        }
    }
}

/// Where a compound value's contents live, and its kind: two values alive at once have the
/// same address and kind only if they share their contents, and so are equal.
fn address(v: &Value) -> Option<(u8, usize)> {
    match v {
        Value::Set(a) => Some((0, a.as_ptr().addr())),
        Value::Seq(a) => Some((1, a.as_ptr().addr())),
        Value::Record(a) => Some((2, a.as_ptr().addr())),
        Value::Fcn(a) => Some((3, a.as_ptr().addr())),
        Value::Lazy(a) => Some((4, Arc::as_ptr(a).addr())),
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => None,
    }
}

/// Hashes words and addresses, which are already well spread or unique, with one multiply.
#[derive(Default)]
pub(crate) struct WordHasher(u64);

impl Hasher for WordHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.write_u64(u64::from(*b));
        }
    }

    fn write_u8(&mut self, n: u8) {
        self.write_u64(u64::from(n));
    }

    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }

    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }
}
