//! The runtime: what operators do to hash-consed values. It still has TLA+'s semantics (32-bit
//! integers, TLC's order); the compiler from spock_ir brings spock's (RFD0004).

use std::{cmp::Ordering, collections::HashMap, hash::BuildHasherDefault, ops::Deref};

use crate::{
    hash::WordHasher,
    order::cmp,
    store::{Kind, Store, StoreWriter},
    word::{Tag, Word},
};

/// Why evaluating compiled code failed, as a message for the user.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Error {
    pub message: String,
}

impl Error {
    pub fn new(message: impl Into<String>) -> Error {
        Error { message: message.into() }
    }

    /// The error, said to have happened while evaluating `what`.
    pub fn context(self, what: &str) -> Error {
        Error { message: format!("evaluating {what}: {}", self.message) }
    }
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

pub(crate) type Result<T> = std::result::Result<T, Error>;

fn err<T>(message: impl Into<String>) -> Result<T> {
    Err(Error::new(message))
}

/// A set's elements: the store's own words, or ones a lazy set was enumerated into.
pub(crate) enum Elements<'s> {
    Stored(&'s [Word]),
    Made(Vec<Word>),
}

impl Deref for Elements<'_> {
    type Target = [Word];
    fn deref(&self) -> &[Word] {
        match self {
            Elements::Stored(words) => words,
            Elements::Made(words) => words,
        }
    }
}

/// One thread's access to the store: it reads every value and appends to one arena.
pub(crate) struct Heap<'s> {
    pub store: &'s Store,
    writer: StoreWriter<'s>,
    /// The sets lazy sets were enumerated into. A lazy set's word always names the same set,
    /// so `ack[p] = Proc`, with `Proc == 1..N`, enumerates `Proc` once per worker.
    normalized: HashMap<Word, Word, BuildHasherDefault<WordHasher>>,
}

/// How many enumerated lazy sets a heap remembers before it forgets them all.
const NORMALIZED_LIMIT: usize = 1 << 12;

/// The most elements `elements` interns a lazy set's enumeration with, so it is remembered.
/// A larger one, such as a `SUBSET` iterated once, is made, used and dropped.
const REMEMBERED_ELEMENTS: usize = 64;

impl<'s> Heap<'s> {
    pub fn new(writer: StoreWriter<'s>) -> Heap<'s> {
        Heap { store: writer.store(), writer, normalized: HashMap::default() }
    }

    pub fn cmp(&self, a: Word, b: Word) -> Ordering {
        cmp(self.store, a, b)
    }

    pub fn intern(&mut self, kind: Kind, words: &[Word]) -> Word {
        self.writer.intern(kind, words)
    }

    // Kinds.

    pub fn kind_name(&self, w: Word) -> &'static str {
        match w.tag() {
            Tag::Bool => "a boolean",
            Tag::Int => "an integer",
            Tag::Str => "a string",
            Tag::Model => "a model value",
            Tag::Set | Tag::Lazy => "a set",
            Tag::Seq => "a tuple",
            Tag::Record => "a record",
            Tag::Fcn => "a function",
        }
    }

    pub fn show(&self, w: Word) -> String {
        show(self.store, w)
    }

    pub fn as_bool(&self, w: Word) -> Result<bool> {
        match w.as_bool() {
            Some(b) => Ok(b),
            None => {
                err(format!("expected a boolean, found {}: {}", self.kind_name(w), self.show(w)))
            }
        }
    }

    pub fn as_int(&self, w: Word) -> Result<i32> {
        match w.as_int() {
            Some(n) => Ok(n),
            None => {
                err(format!("expected an integer, found {}: {}", self.kind_name(w), self.show(w)))
            }
        }
    }

    pub fn is_set(&self, w: Word) -> bool {
        matches!(w.tag(), Tag::Set | Tag::Lazy)
    }

    pub fn is_function(&self, w: Word) -> bool {
        matches!(w.tag(), Tag::Seq | Tag::Record | Tag::Fcn)
    }

    fn lazy_kind(&self, w: Word) -> Option<Kind> {
        (w.tag() == Tag::Lazy).then(|| self.store.get(w).0)
    }

    // Making values.

    /// The set of `elements`, sorted in TLC's order and without duplicates.
    pub fn set(&mut self, mut elements: Vec<Word>) -> Word {
        let store = self.store;
        elements.sort_unstable_by(|a, b| cmp(store, *a, *b));
        elements.dedup();
        self.intern(Kind::Set, &elements)
    }

    /// The set of `elements`, sorted and deduplicated where they are.
    pub fn set_in_place(&mut self, elements: &mut Vec<Word>) -> Word {
        let store = self.store;
        elements.sort_unstable_by(|a, b| cmp(store, *a, *b));
        elements.dedup();
        self.intern(Kind::Set, elements)
    }

    /// The set of `elements`, already sorted and without duplicates.
    pub fn set_sorted(&mut self, elements: &[Word]) -> Word {
        debug_assert!(elements.windows(2).all(|w| self.cmp(w[0], w[1]).is_lt()));
        self.intern(Kind::Set, elements)
    }

    pub fn seq(&mut self, elements: &[Word]) -> Word {
        self.intern(Kind::Seq, elements)
    }

    /// The function mapping each pair's first word to its second, in its one representation:
    /// a sequence over `1..n`, a record over strings, or a function sorted by argument.
    /// Arguments must be distinct.
    pub fn function(&mut self, mut pairs: Vec<(Word, Word)>) -> Word {
        if pairs.is_empty() {
            return self.seq(&[]);
        }
        let store = self.store;
        pairs.sort_unstable_by(|a, b| cmp(store, a.0, b.0));
        let one_to_n = pairs.iter().enumerate().all(|(i, (k, _))| k.as_int() == Some(i as i32 + 1));
        if one_to_n {
            let values: Vec<Word> = pairs.iter().map(|(_, v)| *v).collect();
            return self.seq(&values);
        }
        let flat: Vec<Word> = pairs.iter().flat_map(|(k, v)| [*k, *v]).collect();
        if pairs.iter().all(|(k, _)| k.tag() == Tag::Str) {
            return self.intern(Kind::Record, &flat);
        }
        self.intern(Kind::Fcn, &flat)
    }

    pub fn lazy(&mut self, kind: Kind, params: &[Word]) -> Word {
        self.intern(kind, params)
    }

    pub fn interval(&mut self, a: i32, b: i32) -> Word {
        self.lazy(Kind::Interval, &[Word::int(a), Word::int(b)])
    }

    pub fn boolean(&mut self) -> Word {
        self.set_sorted(&[Word::FALSE, Word::TRUE])
    }

    // Sets.

    /// This value in its one representation: a lazy set enumerated.
    pub fn normalize(&mut self, w: Word) -> Result<Word> {
        if w.tag() != Tag::Lazy {
            return Ok(w);
        }
        if let Some(set) = self.normalized.get(&w) {
            return Ok(*set);
        }
        let elements = self.enumerate(w)?;
        Ok(self.remember_normalized(w, &elements))
    }

    fn remember_normalized(&mut self, lazy: Word, elements: &[Word]) -> Word {
        let set = self.intern(Kind::Set, elements);
        if self.normalized.len() >= NORMALIZED_LIMIT {
            self.normalized.clear();
        }
        self.normalized.insert(lazy, set);
        set
    }

    /// The elements of a set, in order.
    pub fn elements(&mut self, w: Word) -> Result<Elements<'s>> {
        match w.tag() {
            Tag::Set => Ok(Elements::Stored(self.store.words(w))),
            Tag::Lazy => {
                if let Some(set) = self.normalized.get(&w) {
                    return Ok(Elements::Stored(self.store.words(*set)));
                }
                let elements = self.enumerate(w)?;
                if elements.len() > REMEMBERED_ELEMENTS {
                    return Ok(Elements::Made(elements));
                }
                let set = self.remember_normalized(w, &elements);
                Ok(Elements::Stored(self.store.words(set)))
            }
            _ => err(format!("expected a set, found {}: {}", self.kind_name(w), self.show(w))),
        }
    }

    pub fn cardinality(&mut self, w: Word) -> Result<usize> {
        match (w.tag(), self.lazy_kind(w)) {
            (Tag::Set, _) => Ok(self.store.words(w).len()),
            (_, Some(Kind::Interval)) => {
                let p = self.store.words(w);
                let (a, b) = (p[0].as_int().unwrap(), p[1].as_int().unwrap());
                Ok(if b < a { 0 } else { (i64::from(b) - i64::from(a) + 1) as usize })
            }
            (Tag::Lazy, _) => Ok(self.enumerate(w)?.len()),
            _ => err(format!("expected a set, found {}: {}", self.kind_name(w), self.show(w))),
        }
    }

    /// An enumerated set or an interval: TLC's `Reducible` values.
    pub fn is_enumerated(&self, w: Word) -> bool {
        w.tag() == Tag::Set || self.lazy_kind(w) == Some(Kind::Interval)
    }

    pub fn is_finite(&mut self, w: Word) -> Result<bool> {
        if w.tag() == Tag::Set {
            return Ok(true);
        }
        let Some(kind) = self.lazy_kind(w) else {
            return err(format!("expected a set, found {}: {}", self.kind_name(w), self.show(w)));
        };
        let p: Vec<Word> = self.store.words(w).to_vec();
        Ok(match kind {
            Kind::Nat | Kind::Int | Kind::Strings | Kind::Seqs => false,
            Kind::Union => self.is_finite(p[0])? && self.is_finite(p[1])?,
            Kind::Intersection => self.is_finite(p[0])? || self.is_finite(p[1])?,
            Kind::Difference => self.is_finite(p[0])?,
            Kind::Interval => true,
            Kind::Subset => self.is_finite(p[0])?,
            Kind::Functions => self.is_finite(p[0])? && self.is_finite(p[1])?,
            Kind::Records => {
                let mut finite = true;
                for s in p.iter().skip(1).step_by(2) {
                    finite &= self.is_finite(*s)?;
                }
                finite
            }
            Kind::Product => {
                let mut finite = true;
                for s in &p {
                    finite &= self.is_finite(*s)?;
                }
                finite
            }
            Kind::Set | Kind::Seq | Kind::Record | Kind::Fcn => unreachable!("not lazy"),
        })
    }

    /// The elements of a lazy set, sorted and without duplicates (`LazySet::enumerate`).
    fn enumerate(&mut self, w: Word) -> Result<Vec<Word>> {
        let (kind, params) = self.store.get(w);
        let p: Vec<Word> = params.to_vec();
        let mut out: Vec<Word> = match kind {
            Kind::Interval => {
                let (a, b) = (p[0].as_int().unwrap(), p[1].as_int().unwrap());
                return Ok((a..=b).map(Word::int).collect());
            }
            Kind::Subset => {
                let elements = self.elements(p[0])?.to_vec();
                if elements.len() > 24 {
                    return err(format!(
                        "SUBSET of a set with {} elements is too large to enumerate",
                        elements.len()
                    ));
                }
                let mut subsets = Vec::with_capacity(1 << elements.len());
                let mut chosen = Vec::with_capacity(elements.len());
                for mask in 0u32..(1 << elements.len()) {
                    chosen.clear();
                    for (i, e) in elements.iter().enumerate() {
                        if mask & (1 << i) != 0 {
                            chosen.push(*e);
                        }
                    }
                    subsets.push(self.intern(Kind::Set, &chosen));
                }
                subsets
            }
            Kind::Functions => {
                let domain = self.elements(p[0])?.to_vec();
                let range = self.elements(p[1])?.to_vec();
                let mut functions: Vec<Vec<(Word, Word)>> = vec![Vec::with_capacity(domain.len())];
                for x in &domain {
                    let mut next = Vec::with_capacity(functions.len() * range.len());
                    for f in &functions {
                        for y in &range {
                            let mut g = f.clone();
                            g.push((*x, *y));
                            next.push(g);
                        }
                    }
                    functions = next;
                }
                functions.into_iter().map(|pairs| self.function(pairs)).collect()
            }
            Kind::Records => {
                let mut records: Vec<Vec<(Word, Word)>> = vec![Vec::new()];
                for field in p.as_chunks::<2>().0 {
                    let values = self.elements(field[1])?.to_vec();
                    let mut next = Vec::with_capacity(records.len() * values.len());
                    for r in &records {
                        for v in &values {
                            let mut r = r.clone();
                            r.push((field[0], *v));
                            next.push(r);
                        }
                    }
                    records = next;
                }
                records.into_iter().map(|pairs| self.function(pairs)).collect()
            }
            Kind::Product => {
                let mut tuples: Vec<Vec<Word>> = vec![Vec::new()];
                for s in &p {
                    let values = self.elements(*s)?.to_vec();
                    let mut next = Vec::with_capacity(tuples.len() * values.len());
                    for t in &tuples {
                        for v in &values {
                            let mut t = t.clone();
                            t.push(*v);
                            next.push(t);
                        }
                    }
                    tuples = next;
                }
                tuples.into_iter().map(|t| self.seq(&t)).collect()
            }
            Kind::Union => {
                let mut elements = self.elements(p[0])?.to_vec();
                elements.extend(self.elements(p[1])?.iter().copied());
                elements
            }
            Kind::Intersection => {
                let (enumerated, other) =
                    if self.is_finite(p[0])? { (p[0], p[1]) } else { (p[1], p[0]) };
                let mut kept = Vec::new();
                for x in self.elements(enumerated)?.to_vec() {
                    if self.contains(other, x)? {
                        kept.push(x);
                    }
                }
                kept
            }
            Kind::Difference => {
                let mut kept = Vec::new();
                for x in self.elements(p[0])?.to_vec() {
                    if !self.contains(p[1], x)? {
                        kept.push(x);
                    }
                }
                kept
            }
            Kind::Seqs => return err("Seq(S) is infinite, so it can't be enumerated"),
            Kind::Nat => return err("Nat is infinite, so it can't be enumerated"),
            Kind::Int => return err("Int is infinite, so it can't be enumerated"),
            Kind::Strings => return err("STRING is infinite, so it can't be enumerated"),
            Kind::Set | Kind::Seq | Kind::Record | Kind::Fcn => unreachable!("not lazy"),
        };
        let store = self.store;
        out.sort_unstable_by(|a, b| cmp(store, *a, *b));
        out.dedup();
        Ok(out)
    }

    /// Whether `x` is an element of the set `s`.
    pub fn contains(&mut self, s: Word, x: Word) -> Result<bool> {
        let x = self.normalize(x)?;
        match s.tag() {
            Tag::Set => {
                let store = self.store;
                let elements = store.words(s);
                if elements.len() <= 8 {
                    return Ok(elements.contains(&x));
                }
                Ok(elements.binary_search_by(|e| cmp(store, *e, x)).is_ok())
            }
            Tag::Lazy => self.lazy_contains(s, x),
            _ => err(format!(
                "expected a set on the right of \\in, found {}: {}",
                self.kind_name(s),
                self.show(s)
            )),
        }
    }

    fn lazy_contains(&mut self, s: Word, x: Word) -> Result<bool> {
        let store = self.store;
        let (kind, p) = store.get(s);
        Ok(match kind {
            Kind::Interval => {
                matches!(x.as_int(), Some(n) if p[0].as_int().unwrap() <= n && n <= p[1].as_int().unwrap())
            }
            Kind::Nat => matches!(x.as_int(), Some(n) if n >= 0),
            Kind::Int => x.tag() == Tag::Int,
            Kind::Strings => x.tag() == Tag::Str,
            Kind::Union => self.contains(p[0], x)? || self.contains(p[1], x)?,
            Kind::Intersection => self.contains(p[0], x)? && self.contains(p[1], x)?,
            Kind::Difference => self.contains(p[0], x)? && !self.contains(p[1], x)?,
            Kind::Subset => self.is_set(x) && self.subseteq(x, p[0])?,
            Kind::Seqs => match x.tag() {
                Tag::Seq => {
                    for e in self.store.words(x) {
                        if !self.contains(p[0], *e)? {
                            return Ok(false);
                        }
                    }
                    true
                }
                _ => false,
            },
            Kind::Functions => {
                if !self.is_function(x) || !self.has_domain(x, p[0])? {
                    return Ok(false);
                }
                // A sequence holds only its values; other functions hold keys and values.
                let (first, step) = if x.tag() == Tag::Seq { (0, 1) } else { (1, 2) };
                for v in store.words(x).iter().skip(first).step_by(step) {
                    if !self.contains(p[1], *v)? {
                        return Ok(false);
                    }
                }
                true
            }
            Kind::Records => match x.tag() {
                Tag::Record if self.store.words(x).len() == p.len() => {
                    let fields = self.store.words(x);
                    for (set, value) in p.as_chunks::<2>().0.iter().zip(fields.as_chunks::<2>().0) {
                        if set[0] != value[0] || !self.contains(set[1], value[1])? {
                            return Ok(false);
                        }
                    }
                    true
                }
                _ => false,
            },
            Kind::Product => match x.tag() {
                Tag::Seq if self.store.words(x).len() == p.len() => {
                    for (s, e) in p.iter().zip(self.store.words(x)) {
                        if !self.contains(*s, *e)? {
                            return Ok(false);
                        }
                    }
                    true
                }
                _ => false,
            },
            Kind::Set | Kind::Seq | Kind::Record | Kind::Fcn => unreachable!("not lazy"),
        })
    }

    /// Whether the function `f`'s domain is the set `d`, without building the domain.
    fn has_domain(&mut self, f: Word, d: Word) -> Result<bool> {
        let store = self.store;
        let words = store.words(f);
        if f.tag() == Tag::Seq
            && let Some(Kind::Interval) = self.lazy_kind(d)
        {
            let (_, bounds) = store.get(d);
            let (lo, hi) = (bounds[0].as_int().unwrap(), bounds[1].as_int().unwrap());
            return Ok(if words.is_empty() {
                lo > hi
            } else {
                lo == 1 && usize::try_from(hi).is_ok_and(|hi| hi == words.len())
            });
        }
        let d = self.normalize(d)?;
        if d.tag() != Tag::Set {
            return Ok(false);
        }
        let keys = store.words(d);
        Ok(if f.tag() == Tag::Seq {
            keys.len() == words.len()
                && keys.iter().enumerate().all(|(i, k)| *k == Word::int(i as i32 + 1))
        } else {
            keys.len() * 2 == words.len()
                && keys.iter().zip(words.iter().step_by(2)).all(|(k, w)| k == w)
        })
    }

    /// Whether every element of `a` is in `b`.
    pub fn subseteq(&mut self, a: Word, b: Word) -> Result<bool> {
        let elements = self.elements(a)?;
        for &x in elements.iter() {
            if !self.contains(b, x)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// TLA+ equality: lazy sets are compared by their elements (`values_equal`).
    pub fn equal(&mut self, a: Word, b: Word) -> Result<bool> {
        if a.tag() == Tag::Lazy || b.tag() == Tag::Lazy {
            return Ok(self.normalize(a)? == self.normalize(b)?);
        }
        Ok(a == b)
    }

    /// `s \cup t`, `s \cap t` or `s \ t` (`merge_sets`, and lazy when it can't be enumerated).
    pub fn set_op(&mut self, op: SetOp, s: Word, t: Word) -> Result<Word> {
        if s.tag() == Tag::Set && t.tag() == Tag::Set {
            return Ok(self.merge(op, s, t));
        }
        let kind = match op {
            SetOp::Cup => Kind::Union,
            SetOp::Cap => Kind::Intersection,
            SetOp::Minus => Kind::Difference,
        };
        let lazy = self.lazy(kind, &[s, t]);
        if self.is_finite(lazy)? { self.normalize(lazy) } else { Ok(lazy) }
    }

    fn merge(&mut self, op: SetOp, s: Word, t: Word) -> Word {
        let store = self.store;
        let (s, t) = (store.words(s), store.words(t));
        match (op, s, t) {
            (SetOp::Cup, s, [x]) | (SetOp::Cup, [x], s) => {
                return match s.binary_search_by(|e| cmp(store, *e, *x)) {
                    Ok(_) => self.intern(Kind::Set, s),
                    Err(at) => {
                        let mut out = Vec::with_capacity(s.len() + 1);
                        out.extend_from_slice(&s[..at]);
                        out.push(*x);
                        out.extend_from_slice(&s[at..]);
                        self.intern(Kind::Set, &out)
                    }
                };
            }
            (SetOp::Minus, s, [x]) => {
                return match s.binary_search_by(|e| cmp(store, *e, *x)) {
                    Ok(at) => {
                        let mut out = Vec::with_capacity(s.len() - 1);
                        out.extend_from_slice(&s[..at]);
                        out.extend_from_slice(&s[at + 1..]);
                        self.intern(Kind::Set, &out)
                    }
                    Err(_) => self.intern(Kind::Set, s),
                };
            }
            _ => {}
        }
        let mut out = Vec::with_capacity(s.len() + t.len());
        let (mut i, mut j) = (0, 0);
        while i < s.len() && j < t.len() {
            match cmp(store, s[i], t[j]) {
                Ordering::Less => {
                    if matches!(op, SetOp::Cup | SetOp::Minus) {
                        out.push(s[i]);
                    }
                    i += 1;
                }
                Ordering::Greater => {
                    if op == SetOp::Cup {
                        out.push(t[j]);
                    }
                    j += 1;
                }
                Ordering::Equal => {
                    if matches!(op, SetOp::Cup | SetOp::Cap) {
                        out.push(s[i]);
                    }
                    i += 1;
                    j += 1;
                }
            }
        }
        if matches!(op, SetOp::Cup | SetOp::Minus) {
            out.extend_from_slice(&s[i..]);
        }
        if op == SetOp::Cup {
            out.extend_from_slice(&t[j..]);
        }
        self.intern(Kind::Set, &out)
    }

    pub fn big_union(&mut self, s: Word) -> Result<Word> {
        let mut elements = Vec::new();
        for set in self.elements(s)?.to_vec() {
            elements.extend(self.elements(set)?.iter().copied());
        }
        Ok(self.set(elements))
    }

    // Functions.

    /// `f[x]`.
    pub fn apply(&mut self, f: Word, x: Word) -> Result<Word> {
        let store = self.store;
        match f.tag() {
            Tag::Seq => {
                let elements = store.words(f);
                match x.as_int() {
                    Some(i) if i >= 1 && (i as usize) <= elements.len() => {
                        Ok(elements[i as usize - 1])
                    }
                    _ => self.missing(f, x),
                }
            }
            Tag::Record => match self.field_index(f, x) {
                Some(i) => Ok(store.words(f)[2 * i + 1]),
                None => self.missing(f, x),
            },
            Tag::Fcn => {
                let x = self.normalize(x)?;
                match self.key_index(f, x) {
                    Some(i) => Ok(store.words(f)[2 * i + 1]),
                    None => self.missing(f, x),
                }
            }
            _ => err(format!(
                "{} is not a function, so it can't be applied to {}",
                self.show(f),
                self.show(x)
            )),
        }
    }

    fn missing<T>(&self, f: Word, x: Word) -> Result<T> {
        err(format!("{} is not in the domain of {}", self.show(x), self.show(f)))
    }

    /// Where the field `name` is in a record.
    fn field_index(&self, r: Word, name: Word) -> Option<usize> {
        if name.tag() != Tag::Str {
            return None;
        }
        self.store.words(r).iter().step_by(2).position(|n| *n == name)
    }

    /// Where the argument `x` is in a function's sorted arguments.
    fn key_index(&self, f: Word, x: Word) -> Option<usize> {
        let store = self.store;
        let pairs = store.words(f);
        let n = pairs.len() / 2;
        let (mut lo, mut hi) = (0, n);
        while lo < hi {
            let mid = (lo + hi) / 2;
            match cmp(store, pairs[2 * mid], x) {
                Ordering::Less => lo = mid + 1,
                Ordering::Greater => hi = mid,
                Ordering::Equal => return Some(mid),
            }
        }
        None
    }

    /// Whether `x` is in the domain of the function `f`.
    pub fn in_domain(&self, f: Word, x: Word) -> bool {
        match f.tag() {
            Tag::Seq => {
                matches!(x.as_int(), Some(i) if i >= 1 && (i as usize) <= self.store.words(f).len())
            }
            Tag::Record => self.field_index(f, x).is_some(),
            Tag::Fcn => self.key_index(f, x).is_some(),
            _ => false,
        }
    }

    /// A function's arguments and values, in argument order.
    pub fn pairs(&self, f: Word) -> Result<Vec<(Word, Word)>> {
        let words = self.store.words(f);
        match f.tag() {
            Tag::Seq => {
                Ok(words.iter().enumerate().map(|(i, v)| (Word::int(i as i32 + 1), *v)).collect())
            }
            Tag::Record | Tag::Fcn => {
                Ok(words.as_chunks::<2>().0.iter().map(|p| (p[0], p[1])).collect())
            }
            _ => err(format!("expected a function, found {}: {}", self.kind_name(f), self.show(f))),
        }
    }

    pub fn domain(&mut self, f: Word) -> Result<Word> {
        let words = self.store.words(f);
        match f.tag() {
            Tag::Seq => Ok(self.interval(1, words.len() as i32)),
            Tag::Record | Tag::Fcn => {
                let keys: Vec<Word> = words.iter().step_by(2).copied().collect();
                Ok(self.intern(Kind::Set, &keys))
            }
            _ => err(format!("DOMAIN of {}: {}", self.kind_name(f), self.show(f))),
        }
    }

    /// `[f EXCEPT ![x] = v]`. An `x` outside the domain leaves `f` as it is.
    pub fn except(&mut self, f: Word, x: Word, v: Word) -> Result<Word> {
        let store = self.store;
        let (index, kind) = match f.tag() {
            Tag::Seq => match x.as_int() {
                Some(i) if i >= 1 && (i as usize) <= store.words(f).len() => {
                    (i as usize - 1, Kind::Seq)
                }
                _ => return Ok(f),
            },
            Tag::Record => match self.field_index(f, x) {
                Some(i) => (2 * i + 1, Kind::Record),
                None => return Ok(f),
            },
            Tag::Fcn => match self.key_index(f, x) {
                Some(i) => (2 * i + 1, Kind::Fcn),
                None => return Ok(f),
            },
            _ => return err(format!("EXCEPT on {}: {}", self.kind_name(f), self.show(f))),
        };
        let words = store.words(f);
        if words[index] == v {
            return Ok(f);
        }
        let mut words = words.to_vec();
        words[index] = v;
        Ok(self.intern(kind, &words))
    }

    // Integers: 32-bit, and an overflow is an error, as in TLC (`Naturals.java`).

    pub fn arith(&self, op: Arith, a: Word, b: Word) -> Result<Word> {
        let (x, y) = (self.as_int(a)?, self.as_int(b)?);
        let overflow = |what: &str| Error::new(format!("integer overflow in {what}"));
        let n = match op {
            Arith::Plus => x.checked_add(y).ok_or_else(|| overflow("+"))?,
            Arith::Minus => x.checked_sub(y).ok_or_else(|| overflow("-"))?,
            Arith::Times => x.checked_mul(y).ok_or_else(|| overflow("*"))?,
            Arith::Exp => {
                let Ok(e) = u32::try_from(y) else {
                    return err(format!("the exponent of ^ must be a natural number, not {y}"));
                };
                x.checked_pow(e).ok_or_else(|| overflow("^"))?
            }
            Arith::Div => {
                if y == 0 {
                    return err("division by zero in \\div");
                }
                let q = x.checked_div(y).ok_or_else(|| overflow("\\div"))?;
                if x % y != 0 && ((x < 0) != (y < 0)) { q - 1 } else { q }
            }
            Arith::Mod => {
                if y <= 0 {
                    return err(format!("the second argument of % must be positive, not {y}"));
                }
                x.rem_euclid(y)
            }
        };
        Ok(Word::int(n))
    }

    // Sequences.

    pub fn as_seq(&self, s: Word) -> Result<&'s [Word]> {
        match s.tag() {
            Tag::Seq => Ok(self.store.words(s)),
            _ => err(format!("expected a sequence, found {}: {}", self.kind_name(s), self.show(s))),
        }
    }

    pub fn append(&mut self, s: Word, x: Word) -> Result<Word> {
        let x = self.normalize(x)?;
        let mut elements = self.as_seq(s)?.to_vec();
        elements.push(x);
        Ok(self.seq(&elements))
    }

    pub fn concat(&mut self, s: Word, t: Word) -> Result<Word> {
        let mut elements = self.as_seq(s)?.to_vec();
        elements.extend_from_slice(self.as_seq(t)?);
        Ok(self.seq(&elements))
    }

    pub fn head(&self, s: Word) -> Result<Word> {
        match self.as_seq(s)?.first() {
            Some(first) => Ok(*first),
            None => err("Head of the empty sequence"),
        }
    }

    pub fn tail(&mut self, s: Word) -> Result<Word> {
        match self.as_seq(s)?.split_first() {
            Some((_, rest)) => Ok(self.seq(rest)),
            None => err("Tail of the empty sequence"),
        }
    }

    pub fn subseq(&mut self, s: Word, m: Word, n: Word) -> Result<Word> {
        let elements = self.as_seq(s)?;
        let (m, n) = (self.as_int(m)?, self.as_int(n)?);
        if m > n {
            Ok(self.seq(&[]))
        } else if m < 1 || n as usize > elements.len() {
            err(format!("SubSeq({}, {m}, {n}) is out of range", self.show(s)))
        } else {
            Ok(self.seq(&elements[(m - 1) as usize..n as usize]))
        }
    }

    // TLC.

    pub fn merge_fn(&mut self, f: Word, g: Word) -> Result<Word> {
        let mut pairs = self.pairs(f)?;
        for (k, v) in self.pairs(g)? {
            if !self.in_domain(f, k) {
                pairs.push((k, v));
            }
        }
        Ok(self.function(pairs))
    }

    pub fn permutations(&mut self, s: Word) -> Result<Word> {
        let elements = self.elements(s)?.to_vec();
        let mut order: Vec<usize> = (0..elements.len()).collect();
        let mut all = Vec::new();
        permute(&mut order, 0, &mut |order| {
            all.push(
                elements
                    .iter()
                    .copied()
                    .zip(order.iter().map(|&i| elements[i]))
                    .collect::<Vec<_>>(),
            );
        });
        let functions: Vec<Word> = all.into_iter().map(|pairs| self.function(pairs)).collect();
        Ok(self.set(functions))
    }
}

/// Calls `f` with every ordering of `order[k..]`, keeping `order[..k]`.
fn permute(order: &mut Vec<usize>, k: usize, f: &mut dyn FnMut(&[usize])) {
    if k == order.len() {
        f(order);
        return;
    }
    for i in k..order.len() {
        order.swap(k, i);
        permute(order, k + 1, f);
        order.swap(k, i);
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum SetOp {
    Cup,
    Cap,
    Minus,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Arith {
    Plus,
    Minus,
    Times,
    Exp,
    Div,
    Mod,
}

/// How `w` is printed in traces and messages.
pub(crate) fn show(store: &Store, w: Word) -> String {
    let mut out = String::new();
    write_word(store, w, &mut out);
    out
}

fn write_all(store: &Store, words: &[Word], separator: &str, out: &mut String) {
    for (i, w) in words.iter().enumerate() {
        if i > 0 {
            out.push_str(separator);
        }
        write_word(store, *w, out);
    }
}

fn write_word(store: &Store, w: Word, out: &mut String) {
    use std::fmt::Write;
    match w.tag() {
        Tag::Bool => out.push_str(if w == Word::TRUE { "TRUE" } else { "FALSE" }),
        Tag::Int => {
            let _ = write!(out, "{}", w.as_int().expect("an integer"));
        }
        Tag::Str => {
            let _ = write!(out, "{:?}", w.as_text().expect("a string"));
        }
        Tag::Model => out.push_str(w.as_text().expect("a model value")),
        Tag::Set => {
            out.push('{');
            write_all(store, store.words(w), ", ", out);
            out.push('}');
        }
        Tag::Seq => {
            out.push_str("<<");
            write_all(store, store.words(w), ", ", out);
            out.push_str(">>");
        }
        Tag::Record => {
            out.push('[');
            for (i, field) in store.words(w).as_chunks::<2>().0.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push_str(field[0].as_text().expect("a field name"));
                out.push_str(" |-> ");
                write_word(store, field[1], out);
            }
            out.push(']');
        }
        Tag::Fcn => {
            out.push('(');
            for (i, pair) in store.words(w).as_chunks::<2>().0.iter().enumerate() {
                if i > 0 {
                    out.push_str(" @@ ");
                }
                write_word(store, pair[0], out);
                out.push_str(" :> ");
                write_word(store, pair[1], out);
            }
            out.push(')');
        }
        Tag::Lazy => {
            let (kind, p) = store.get(w);
            match kind {
                Kind::Interval => {
                    let _ = write!(out, "{}..{}", p[0].as_int().unwrap(), p[1].as_int().unwrap());
                }
                Kind::Nat => out.push_str("Nat"),
                Kind::Int => out.push_str("Int"),
                Kind::Strings => out.push_str("STRING"),
                Kind::Subset => {
                    out.push_str("SUBSET ");
                    write_word(store, p[0], out);
                }
                Kind::Seqs => {
                    out.push_str("Seq(");
                    write_word(store, p[0], out);
                    out.push(')');
                }
                Kind::Functions => {
                    out.push('[');
                    write_word(store, p[0], out);
                    out.push_str(" -> ");
                    write_word(store, p[1], out);
                    out.push(']');
                }
                Kind::Records => {
                    out.push('[');
                    for (i, field) in p.as_chunks::<2>().0.iter().enumerate() {
                        if i > 0 {
                            out.push_str(", ");
                        }
                        out.push_str(field[0].as_text().expect("a field name"));
                        out.push_str(" : ");
                        write_word(store, field[1], out);
                    }
                    out.push(']');
                }
                Kind::Product => write_all(store, p, " \\X ", out),
                Kind::Union | Kind::Intersection | Kind::Difference => {
                    let op = match kind {
                        Kind::Union => " \\cup ",
                        Kind::Intersection => " \\cap ",
                        _ => " \\ ",
                    };
                    write_word(store, p[0], out);
                    out.push_str(op);
                    write_word(store, p[1], out);
                }
                Kind::Set | Kind::Seq | Kind::Record | Kind::Fcn => unreachable!("not lazy"),
            }
        }
    }
}
