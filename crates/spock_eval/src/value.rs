//! Values: what expressions evaluate to, and what states hold.
//!
//! A value stored in a state, a set or a function is canonical: each TLA+ value has exactly one
//! representation, so the derived equality and hash are TLA+'s equality. A function is a `Seq`
//! when its domain is `1..n` (tuples, sequences and the empty function), a `Record` when its
//! domain is a nonempty set of strings, and a `Fcn` otherwise. A set is sorted, without
//! duplicates. Only an expression's result may be a `Lazy` set: it is enumerated when stored.
//!
//! Within a kind, the order is TLC's: shorter sets, tuples, records and functions come first,
//! then element by element. Strings and model values are ordered alphabetically, where TLC
//! orders them by when it first saw them (RFD0001, Known divergence). This order decides which
//! element `CHOOSE` picks.

use std::{
    cmp::Ordering,
    collections::HashSet,
    fmt,
    sync::{Arc, Mutex, OnceLock},
};

use crate::error::{EvalError, Result};

/// A string, or a model value's name. Strings are interned and never freed, as TLC's are
/// (`UniqueString`), so a value holding one is copied without counting references: workers
/// that bind the same model value don't contend for a reference count.
pub type Str = &'static str;

/// The one `Str` for this spelling, so comparing two of them, as a record's field with the
/// one looked up, is mostly comparing two pointers.
pub fn intern(text: &str) -> Str {
    static STRINGS: OnceLock<Mutex<HashSet<&'static str>>> = OnceLock::new();
    let mut strings = STRINGS.get_or_init(Default::default).lock().expect("the interner");
    if let Some(s) = strings.get(text) {
        return s;
    }
    let s: &'static str = Box::leak(text.into());
    strings.insert(s);
    s
}

/// A string's order: alphabetical, and equal without looking when it is the same string.
fn cmp_str(a: &Str, b: &Str) -> Ordering {
    if std::ptr::eq(*a, *b) { Ordering::Equal } else { a.cmp(b) }
}

/// Where the field `name` is in a record's fields, sorted by name.
fn field_index<T>(fields: &[(Str, T)], name: &Str) -> Option<usize> {
    fields
        .iter()
        .position(|(f, _)| std::ptr::eq(*f, *name))
        .or_else(|| fields.binary_search_by(|(f, _)| f.cmp(name)).ok())
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Value {
    Bool(bool),
    Int(i64),
    Str(Str),
    /// A model value, from a config. It equals only itself.
    Model(Str),
    /// A finite set: sorted, no duplicates, every element canonical.
    Set(Arc<[Value]>),
    /// A function with domain `1..n`: a tuple or a sequence. `<<>>` is every empty function.
    Seq(Arc<[Value]>),
    /// A function whose domain is a nonempty set of strings, sorted by field.
    Record(Arc<[(Str, Value)]>),
    /// Any other function, sorted by argument.
    Fcn(Arc<[(Value, Value)]>),
    /// A set kept symbolic until it must be enumerated. Never canonical.
    Lazy(Arc<LazySet>),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum LazySet {
    /// `a..b`
    Interval(i64, i64),
    /// `SUBSET s`
    Subset(Value),
    /// `[s -> t]`
    Functions(Value, Value),
    /// `[a : s, b : t]`, sorted by field.
    Records(Vec<(Str, Value)>),
    /// `s \X t \X u`
    Product(Vec<Value>),
    /// `Seq(s)`
    Seqs(Value),
    /// `s \cup t`, `s \cap t` and `s \ t` when they can't be enumerated: kept for membership.
    Union(Value, Value),
    Intersection(Value, Value),
    Difference(Value, Value),
    Nat,
    Int,
    Strings,
}

/// A permutation of model values, as a SYMMETRY set gives: the values it moves, each with
/// its image, sorted by the value moved. The identity moves none.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Perm(Vec<(Str, Str)>);

impl Perm {
    /// The permutation that sends each `from` to its `to`. `None` unless every value is a
    /// model value and no two values have one image.
    pub fn new(pairs: impl IntoIterator<Item = (Str, Str)>) -> Option<Perm> {
        let mut moves: Vec<(Str, Str)> = pairs.into_iter().filter(|(a, b)| a != b).collect();
        moves.sort_unstable();
        moves.dedup();
        let mut images: Vec<Str> = moves.iter().map(|(_, b)| *b).collect();
        images.sort_unstable();
        images.dedup();
        let froms: Vec<Str> = moves.iter().map(|(a, _)| *a).collect();
        let distinct_froms = froms.windows(2).all(|w| w[0] != w[1]);
        (images.len() == moves.len() && distinct_froms).then_some(Perm(moves))
    }

    pub fn is_identity(&self) -> bool {
        self.0.is_empty()
    }

    /// The image of the model value `m`.
    pub fn get(&self, m: Str) -> Str {
        self.0.iter().find(|(a, _)| std::ptr::eq(*a, m) || *a == m).map_or(m, |(_, b)| b)
    }

    /// `self` after `other`: `m` goes to `self(other(m))`.
    pub fn compose(&self, other: &Perm) -> Perm {
        let mut moved: Vec<Str> = self.0.iter().chain(&other.0).map(|(a, _)| *a).collect();
        moved.sort_unstable();
        moved.dedup();
        Perm::new(moved.into_iter().map(|m| (m, self.get(other.get(m))))).expect("a permutation")
    }
}

pub const TRUE: Value = Value::Bool(true);
pub const FALSE: Value = Value::Bool(false);

impl Value {
    fn rank(&self) -> u8 {
        match self {
            Value::Bool(_) => 0,
            Value::Int(_) => 1,
            Value::Str(_) => 2,
            Value::Model(_) => 3,
            Value::Set(_) => 4,
            Value::Seq(_) => 5,
            Value::Record(_) => 6,
            Value::Fcn(_) => 7,
            Value::Lazy(_) => 8,
        }
    }

    pub fn str(text: &str) -> Value {
        Value::Str(intern(text))
    }

    /// The set of `elements`, sorted and without duplicates. Each element must be canonical.
    pub fn set(mut elements: Vec<Value>) -> Value {
        elements.sort_unstable();
        elements.dedup();
        Value::Set(elements.into())
    }

    pub fn empty_set() -> Value {
        Value::Set(Arc::from([]))
    }

    pub fn seq(elements: Vec<Value>) -> Value {
        Value::Seq(elements.into())
    }

    /// The function mapping each pair's first value to its second, in its canonical
    /// representation. Arguments must be distinct and canonical.
    pub fn function(mut pairs: Vec<(Value, Value)>) -> Value {
        if pairs.is_empty() {
            return Value::Seq(Arc::from([]));
        }
        pairs.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        let is_one_to_n =
            pairs.iter().enumerate().all(|(i, (k, _))| *k == Value::Int(i as i64 + 1));
        if is_one_to_n {
            return Value::Seq(pairs.into_iter().map(|(_, v)| v).collect());
        }
        if pairs.iter().all(|(k, _)| matches!(k, Value::Str(_))) {
            let fields = pairs
                .into_iter()
                .map(|(k, v)| match k {
                    Value::Str(s) => (s, v),
                    _ => unreachable!("checked above"),
                })
                .collect();
            return Value::Record(fields);
        }
        Value::Fcn(pairs.into())
    }

    pub fn record(fields: Vec<(Str, Value)>) -> Value {
        Value::function(fields.into_iter().map(|(k, v)| (Value::Str(k), v)).collect())
    }

    pub fn lazy(set: LazySet) -> Value {
        Value::Lazy(Arc::new(set))
    }

    pub fn kind(&self) -> &'static str {
        match self {
            Value::Bool(_) => "a boolean",
            Value::Int(_) => "an integer",
            Value::Str(_) => "a string",
            Value::Model(_) => "a model value",
            Value::Set(_) | Value::Lazy(_) => "a set",
            Value::Seq(_) => "a tuple",
            Value::Record(_) => "a record",
            Value::Fcn(_) => "a function",
        }
    }

    pub fn as_bool(&self) -> Result<bool> {
        match self {
            Value::Bool(b) => Ok(*b),
            other => {
                Err(EvalError::new(format!("expected a boolean, found {}: {other}", other.kind())))
            }
        }
    }

    pub fn as_int(&self) -> Result<i64> {
        match self {
            Value::Int(n) => Ok(*n),
            other => {
                Err(EvalError::new(format!("expected an integer, found {}: {other}", other.kind())))
            }
        }
    }

    pub fn is_set(&self) -> bool {
        matches!(self, Value::Set(_) | Value::Lazy(_))
    }

    pub fn is_function(&self) -> bool {
        matches!(self, Value::Seq(_) | Value::Record(_) | Value::Fcn(_))
    }

    /// This value in canonical form: a lazy set enumerated.
    pub fn normalize(self) -> Result<Value> {
        match self {
            Value::Lazy(set) => Ok(Value::Set(set.enumerate()?.into())),
            other => Ok(other),
        }
    }

    /// The elements of a set, in order.
    pub fn elements(&self) -> Result<Arc<[Value]>> {
        match self {
            Value::Set(elements) => Ok(elements.clone()),
            Value::Lazy(set) => Ok(set.enumerate()?.into()),
            other => {
                Err(EvalError::new(format!("expected a set, found {}: {other}", other.kind())))
            }
        }
    }

    pub fn cardinality(&self) -> Result<usize> {
        match self {
            Value::Set(elements) => Ok(elements.len()),
            Value::Lazy(set) => match &**set {
                LazySet::Interval(a, b) => Ok(if b < a { 0 } else { (b - a + 1) as usize }),
                _ => Ok(set.enumerate()?.len()),
            },
            other => {
                Err(EvalError::new(format!("expected a set, found {}: {other}", other.kind())))
            }
        }
    }

    /// An enumerated set or an interval: TLC's `Reducible` set values, the ones it builds a
    /// function over as soon as it evaluates the function's definition.
    pub fn is_enumerated(&self) -> bool {
        match self {
            Value::Set(_) => true,
            Value::Lazy(set) => matches!(**set, LazySet::Interval(..)),
            _ => false,
        }
    }

    pub fn is_finite_set(&self) -> Result<bool> {
        match self {
            Value::Set(_) => Ok(true),
            Value::Lazy(set) => Ok(match &**set {
                LazySet::Nat | LazySet::Int | LazySet::Strings | LazySet::Seqs(_) => false,
                LazySet::Union(s, t) => s.is_finite_set()? && t.is_finite_set()?,
                LazySet::Intersection(s, t) => s.is_finite_set()? || t.is_finite_set()?,
                LazySet::Difference(s, _) => s.is_finite_set()?,
                LazySet::Interval(..) => true,
                LazySet::Subset(s) => s.is_finite_set()?,
                LazySet::Functions(s, t) => s.is_finite_set()? && t.is_finite_set()?,
                LazySet::Records(fields) => {
                    let mut finite = true;
                    for (_, s) in fields {
                        finite &= s.is_finite_set()?;
                    }
                    finite
                }
                LazySet::Product(sets) => {
                    let mut finite = true;
                    for s in sets {
                        finite &= s.is_finite_set()?;
                    }
                    finite
                }
            }),
            other => {
                Err(EvalError::new(format!("expected a set, found {}: {other}", other.kind())))
            }
        }
    }

    /// Whether `x` is an element of this set. `x` may be lazy.
    pub fn contains(&self, x: &Value) -> Result<bool> {
        let x = match x {
            Value::Lazy(_) => &x.clone().normalize()?,
            x => x,
        };
        match self {
            Value::Set(elements) => Ok(elements.binary_search(x).is_ok()),
            Value::Lazy(set) => set.contains(x),
            other => Err(EvalError::new(format!(
                "expected a set on the right of \\in, found {}: {other}",
                other.kind()
            ))),
        }
    }

    /// Whether every element of this set is in `other`.
    pub fn is_subset_of(&self, other: &Value) -> Result<bool> {
        for x in self.elements()?.iter() {
            if !other.contains(x)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `f[x]`.
    pub fn apply(&self, x: &Value) -> Result<Value> {
        let missing = || EvalError::new(format!("{x} is not in the domain of {self}"));
        match self {
            Value::Seq(elements) => match x {
                Value::Int(i) if *i >= 1 && (*i as usize) <= elements.len() => {
                    Ok(elements[*i as usize - 1].clone())
                }
                _ => Err(missing()),
            },
            Value::Record(fields) => match x {
                Value::Str(name) => {
                    field_index(fields, name).map(|i| fields[i].1.clone()).ok_or_else(missing)
                }
                _ => Err(missing()),
            },
            Value::Fcn(pairs) => {
                let x = x.clone().normalize()?;
                pairs
                    .binary_search_by(|(k, _)| k.cmp(&x))
                    .map(|i| pairs[i].1.clone())
                    .map_err(|_| missing())
            }
            other => Err(EvalError::new(format!(
                "{other} is not a function, so it can't be applied to {x}"
            ))),
        }
    }

    /// Whether `x` is in this function's domain.
    pub fn in_domain(&self, x: &Value) -> bool {
        match (self, x) {
            (Value::Seq(elements), Value::Int(i)) => *i >= 1 && (*i as usize) <= elements.len(),
            (Value::Record(fields), Value::Str(name)) => field_index(fields, name).is_some(),
            (Value::Fcn(pairs), x) => pairs.binary_search_by(|(k, _)| k.cmp(x)).is_ok(),
            _ => false,
        }
    }

    /// The pairs of a function, in argument order.
    pub fn pairs(&self) -> Result<Vec<(Value, Value)>> {
        match self {
            Value::Seq(elements) => Ok(elements
                .iter()
                .enumerate()
                .map(|(i, v)| (Value::Int(i as i64 + 1), v.clone()))
                .collect()),
            Value::Record(fields) => {
                Ok(fields.iter().map(|(f, v)| (Value::Str(f), v.clone())).collect())
            }
            Value::Fcn(pairs) => Ok(pairs.to_vec()),
            other => {
                Err(EvalError::new(format!("expected a function, found {}: {other}", other.kind())))
            }
        }
    }

    pub fn domain(&self) -> Result<Value> {
        match self {
            Value::Seq(elements) => Ok(Value::lazy(LazySet::Interval(1, elements.len() as i64))),
            Value::Record(fields) => {
                Ok(Value::Set(fields.iter().map(|(f, _)| Value::Str(f)).collect()))
            }
            Value::Fcn(pairs) => Ok(Value::Set(pairs.iter().map(|(k, _)| k.clone()).collect())),
            other => Err(EvalError::new(format!("DOMAIN of {}: {other}", other.kind()))),
        }
    }

    /// `[f EXCEPT ![x] = v]`. An `x` outside the domain leaves the function as it is.
    pub fn except(&self, x: &Value, v: Value) -> Result<Value> {
        match self {
            Value::Seq(elements) => match x {
                Value::Int(i) if *i >= 1 && (*i as usize) <= elements.len() => {
                    let mut elements = elements.to_vec();
                    elements[*i as usize - 1] = v;
                    Ok(Value::Seq(elements.into()))
                }
                _ => Ok(self.clone()),
            },
            Value::Record(fields) => match x {
                Value::Str(name) => match field_index(fields, name) {
                    Some(i) => {
                        let mut fields = fields.to_vec();
                        fields[i].1 = v;
                        Ok(Value::Record(fields.into()))
                    }
                    None => Ok(self.clone()),
                },
                _ => Ok(self.clone()),
            },
            Value::Fcn(pairs) => match pairs.binary_search_by(|(k, _)| k.cmp(x)) {
                Ok(i) => {
                    let mut pairs = pairs.to_vec();
                    pairs[i].1 = v;
                    Ok(Value::Fcn(pairs.into()))
                }
                Err(_) => Ok(self.clone()),
            },
            other => Err(EvalError::new(format!("EXCEPT on {}: {other}", other.kind()))),
        }
    }

    pub fn as_seq(&self) -> Result<&Arc<[Value]>> {
        match self {
            Value::Seq(elements) => Ok(elements),
            other => {
                Err(EvalError::new(format!("expected a sequence, found {}: {other}", other.kind())))
            }
        }
    }
}

impl LazySet {
    pub fn enumerate(&self) -> Result<Vec<Value>> {
        let mut out: Vec<Value> = match self {
            LazySet::Interval(a, b) => return Ok((*a..=*b).map(Value::Int).collect()),
            LazySet::Subset(s) => {
                let elements = s.elements()?;
                if elements.len() > 24 {
                    return Err(EvalError::new(format!(
                        "SUBSET of a set with {} elements is too large to enumerate",
                        elements.len()
                    )));
                }
                (0u32..(1 << elements.len()))
                    .map(|mask| {
                        let subset = elements
                            .iter()
                            .enumerate()
                            .filter(|(i, _)| mask & (1 << i) != 0)
                            .map(|(_, e)| e.clone())
                            .collect::<Vec<_>>();
                        Value::Set(subset.into())
                    })
                    .collect()
            }
            LazySet::Functions(s, t) => {
                let domain = s.elements()?;
                let range = t.elements()?;
                let mut functions = vec![Vec::with_capacity(domain.len())];
                for x in domain.iter() {
                    let mut next = Vec::with_capacity(functions.len() * range.len());
                    for f in &functions {
                        for y in range.iter() {
                            let mut g: Vec<(Value, Value)> = f.clone();
                            g.push((x.clone(), y.clone()));
                            next.push(g);
                        }
                    }
                    functions = next;
                }
                functions.into_iter().map(Value::function).collect()
            }
            LazySet::Records(fields) => {
                let mut records: Vec<Vec<(Str, Value)>> = vec![Vec::new()];
                for (name, s) in fields {
                    let values = s.elements()?;
                    let mut next = Vec::with_capacity(records.len() * values.len());
                    for r in &records {
                        for v in values.iter() {
                            let mut r = r.clone();
                            r.push((*name, v.clone()));
                            next.push(r);
                        }
                    }
                    records = next;
                }
                records.into_iter().map(Value::record).collect()
            }
            LazySet::Product(sets) => {
                let mut tuples: Vec<Vec<Value>> = vec![Vec::new()];
                for s in sets {
                    let values = s.elements()?;
                    let mut next = Vec::with_capacity(tuples.len() * values.len());
                    for t in &tuples {
                        for v in values.iter() {
                            let mut t = t.clone();
                            t.push(v.clone());
                            next.push(t);
                        }
                    }
                    tuples = next;
                }
                tuples.into_iter().map(Value::seq).collect()
            }
            LazySet::Union(s, t) => {
                let mut elements = s.elements()?.to_vec();
                elements.extend(t.elements()?.iter().cloned());
                elements
            }
            LazySet::Intersection(s, t) => {
                let (enumerated, other) = if s.is_finite_set()? { (s, t) } else { (t, s) };
                let mut kept = Vec::new();
                for x in enumerated.elements()?.iter() {
                    if other.contains(x)? {
                        kept.push(x.clone());
                    }
                }
                kept
            }
            LazySet::Difference(s, t) => {
                let mut kept = Vec::new();
                for x in s.elements()?.iter() {
                    if !t.contains(x)? {
                        kept.push(x.clone());
                    }
                }
                kept
            }
            LazySet::Seqs(_) => {
                return Err(EvalError::new("Seq(S) is infinite, so it can't be enumerated"));
            }
            LazySet::Nat => {
                return Err(EvalError::new("Nat is infinite, so it can't be enumerated"));
            }
            LazySet::Int => {
                return Err(EvalError::new("Int is infinite, so it can't be enumerated"));
            }
            LazySet::Strings => {
                return Err(EvalError::new("STRING is infinite, so it can't be enumerated"));
            }
        };
        out.sort_unstable();
        out.dedup();
        Ok(out)
    }

    pub fn contains(&self, x: &Value) -> Result<bool> {
        Ok(match self {
            LazySet::Interval(a, b) => matches!(x, Value::Int(n) if a <= n && n <= b),
            LazySet::Nat => matches!(x, Value::Int(n) if *n >= 0),
            LazySet::Int => matches!(x, Value::Int(_)),
            LazySet::Strings => matches!(x, Value::Str(_)),
            LazySet::Union(s, t) => s.contains(x)? || t.contains(x)?,
            LazySet::Intersection(s, t) => s.contains(x)? && t.contains(x)?,
            LazySet::Difference(s, t) => s.contains(x)? && !t.contains(x)?,
            LazySet::Subset(s) => x.is_set() && x.is_subset_of(s)?,
            LazySet::Seqs(s) => match x {
                Value::Seq(elements) => {
                    for e in elements.iter() {
                        if !s.contains(e)? {
                            return Ok(false);
                        }
                    }
                    true
                }
                _ => false,
            },
            LazySet::Functions(s, t) => {
                if !x.is_function() {
                    return Ok(false);
                }
                let domain = x.domain()?.normalize()?;
                if domain != s.clone().normalize()? {
                    return Ok(false);
                }
                for (_, v) in x.pairs()? {
                    if !t.contains(&v)? {
                        return Ok(false);
                    }
                }
                true
            }
            LazySet::Records(fields) => match x {
                Value::Record(values) if values.len() == fields.len() => {
                    for ((name, s), (field, v)) in fields.iter().zip(values.iter()) {
                        if name != field || !s.contains(v)? {
                            return Ok(false);
                        }
                    }
                    true
                }
                _ => false,
            },
            LazySet::Product(sets) => match x {
                Value::Seq(elements) if elements.len() == sets.len() => {
                    for (s, e) in sets.iter().zip(elements.iter()) {
                        if !s.contains(e)? {
                            return Ok(false);
                        }
                    }
                    true
                }
                _ => false,
            },
        })
    }
}

/// Shorter first, then element by element, as TLC orders sets, tuples and functions.
fn shortlex<T: Ord>(a: &[T], b: &[T]) -> Ordering {
    a.len().cmp(&b.len()).then_with(|| a.cmp(b))
}

impl Ord for Value {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Value::Bool(a), Value::Bool(b)) => a.cmp(b),
            (Value::Int(a), Value::Int(b)) => a.cmp(b),
            (Value::Str(a), Value::Str(b)) => cmp_str(a, b),
            (Value::Model(a), Value::Model(b)) => cmp_str(a, b),
            (Value::Set(a), Value::Set(b)) => shortlex(a, b),
            (Value::Seq(a), Value::Seq(b)) => shortlex(a, b),
            (Value::Record(a), Value::Record(b)) => a.len().cmp(&b.len()).then_with(|| {
                let names = a
                    .iter()
                    .zip(b.iter())
                    .map(|((f, _), (g, _))| cmp_str(f, g))
                    .find(|o| o.is_ne())
                    .unwrap_or(Ordering::Equal);
                names.then_with(|| a.iter().map(|(_, v)| v).cmp(b.iter().map(|(_, v)| v)))
            }),
            (Value::Fcn(a), Value::Fcn(b)) => shortlex(a, b),
            (Value::Lazy(a), Value::Lazy(b)) => a.cmp(b),
            _ => self.rank().cmp(&other.rank()),
        }
    }
}

impl PartialOrd for Value {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn write_list<T>(
    f: &mut fmt::Formatter<'_>,
    items: impl IntoIterator<Item = T>,
    mut each: impl FnMut(&mut fmt::Formatter<'_>, T) -> fmt::Result,
) -> fmt::Result {
    for (i, item) in items.into_iter().enumerate() {
        if i > 0 {
            write!(f, ", ")?;
        }
        each(f, item)?;
    }
    Ok(())
}

/// Values print as TLA+ expressions.
impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::Bool(true) => write!(f, "TRUE"),
            Value::Bool(false) => write!(f, "FALSE"),
            Value::Int(n) => write!(f, "{n}"),
            Value::Str(s) => write!(f, "{s:?}"),
            Value::Model(name) => write!(f, "{name}"),
            Value::Set(elements) => {
                write!(f, "{{")?;
                write_list(f, elements.iter(), |f, e| write!(f, "{e}"))?;
                write!(f, "}}")
            }
            Value::Seq(elements) => {
                write!(f, "<<")?;
                write_list(f, elements.iter(), |f, e| write!(f, "{e}"))?;
                write!(f, ">>")
            }
            Value::Record(fields) => {
                write!(f, "[")?;
                write_list(f, fields.iter(), |f, (name, v)| write!(f, "{name} |-> {v}"))?;
                write!(f, "]")
            }
            Value::Fcn(pairs) => {
                write!(f, "(")?;
                for (i, (k, v)) in pairs.iter().enumerate() {
                    if i > 0 {
                        write!(f, " @@ ")?;
                    }
                    write!(f, "{k} :> {v}")?;
                }
                write!(f, ")")
            }
            Value::Lazy(set) => match &**set {
                LazySet::Interval(a, b) => write!(f, "{a}..{b}"),
                LazySet::Subset(s) => write!(f, "SUBSET {s}"),
                LazySet::Functions(s, t) => write!(f, "[{s} -> {t}]"),
                LazySet::Records(fields) => {
                    write!(f, "[")?;
                    write_list(f, fields.iter(), |f, (name, s)| write!(f, "{name} : {s}"))?;
                    write!(f, "]")
                }
                LazySet::Product(sets) => write_list(f, sets.iter(), |f, s| write!(f, "{s}")),
                LazySet::Seqs(s) => write!(f, "Seq({s})"),
                LazySet::Union(s, t) => write!(f, "({s} \\cup {t})"),
                LazySet::Intersection(s, t) => write!(f, "({s} \\cap {t})"),
                LazySet::Difference(s, t) => write!(f, "({s} \\ {t})"),
                LazySet::Nat => write!(f, "Nat"),
                LazySet::Int => write!(f, "Int"),
                LazySet::Strings => write!(f, "STRING"),
            },
        }
    }
}

impl Value {
    /// This value with each model value replaced by its image under `perm`.
    pub fn permute(&self, perm: &Perm) -> Value {
        match self {
            Value::Bool(_) | Value::Int(_) | Value::Str(_) => self.clone(),
            Value::Model(m) => Value::Model(perm.get(m)),
            Value::Set(elements) => Value::set(elements.iter().map(|x| x.permute(perm)).collect()),
            Value::Seq(elements) => Value::Seq(elements.iter().map(|x| x.permute(perm)).collect()),
            Value::Record(fields) => {
                Value::Record(fields.iter().map(|(f, v)| (*f, v.permute(perm))).collect())
            }
            Value::Fcn(pairs) => Value::function(
                pairs.iter().map(|(k, v)| (k.permute(perm), v.permute(perm))).collect(),
            ),
            Value::Lazy(set) => Value::lazy(set.permute(perm)),
        }
    }
}

impl LazySet {
    fn permute(&self, perm: &Perm) -> LazySet {
        match self {
            LazySet::Interval(..) | LazySet::Nat | LazySet::Int | LazySet::Strings => self.clone(),
            LazySet::Subset(s) => LazySet::Subset(s.permute(perm)),
            LazySet::Functions(s, t) => LazySet::Functions(s.permute(perm), t.permute(perm)),
            LazySet::Records(fields) => {
                LazySet::Records(fields.iter().map(|(f, s)| (*f, s.permute(perm))).collect())
            }
            LazySet::Product(sets) => {
                LazySet::Product(sets.iter().map(|s| s.permute(perm)).collect())
            }
            LazySet::Seqs(s) => LazySet::Seqs(s.permute(perm)),
            LazySet::Union(s, t) => LazySet::Union(s.permute(perm), t.permute(perm)),
            LazySet::Intersection(s, t) => LazySet::Intersection(s.permute(perm), t.permute(perm)),
            LazySet::Difference(s, t) => LazySet::Difference(s.permute(perm), t.permute(perm)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int(n: i64) -> Value {
        Value::Int(n)
    }

    #[test]
    fn functions_take_one_representation() {
        let tuple = Value::function(vec![(int(2), int(20)), (int(1), int(10))]);
        assert_eq!(tuple, Value::seq(vec![int(10), int(20)]));
        let record = Value::function(vec![(Value::str("b"), int(2)), (Value::str("a"), int(1))]);
        assert_eq!(record, Value::record(vec![("a", int(1)), ("b", int(2))]));
        assert_eq!(Value::function(vec![]), Value::seq(vec![]));
        assert!(matches!(Value::function(vec![(int(0), int(1))]), Value::Fcn(_)));
    }

    #[test]
    fn sets_are_ordered_shortest_first() {
        let s = Value::set(vec![
            Value::set(vec![int(1), int(2)]),
            Value::set(vec![int(3)]),
            Value::empty_set(),
        ]);
        assert_eq!(s.to_string(), "{{}, {3}, {1, 2}}");
    }

    #[test]
    fn lazy_sets_enumerate_and_test_membership() {
        let interval = Value::lazy(LazySet::Interval(1, 3));
        let functions =
            Value::lazy(LazySet::Functions(interval.clone(), Value::set(vec![FALSE, TRUE])));
        assert_eq!(functions.cardinality().unwrap(), 8);
        assert!(functions.contains(&Value::seq(vec![TRUE, FALSE, TRUE])).unwrap());
        assert!(!functions.contains(&Value::seq(vec![TRUE])).unwrap());
        let subsets = Value::lazy(LazySet::Subset(interval));
        assert_eq!(subsets.elements().unwrap().len(), 8);
        assert!(subsets.contains(&Value::set(vec![int(1), int(3)])).unwrap());
    }

    #[test]
    fn except_outside_the_domain_changes_nothing() {
        let f = Value::seq(vec![int(1), int(2)]);
        assert_eq!(f.except(&int(3), int(9)).unwrap(), f);
        assert_eq!(f.except(&int(2), int(9)).unwrap(), Value::seq(vec![int(1), int(9)]));
    }

    #[test]
    fn a_permutation_renames_model_values_and_keeps_values_canonical() {
        let (a, b, c) = (Value::Model("a"), Value::Model("b"), Value::Model("c"));
        let swap = Perm::new([("a", "b"), ("b", "a")]).unwrap();
        let rotate = Perm::new([("a", "b"), ("b", "c"), ("c", "a")]).unwrap();
        assert!(Perm::new([("a", "b"), ("c", "b")]).is_none(), "not one-to-one");
        assert!(Perm::new([("a", "a")]).unwrap().is_identity());
        // A set is sorted again, and a function's domain too.
        let set = Value::set(vec![a.clone(), c.clone()]);
        assert_eq!(set.permute(&swap), Value::set(vec![b.clone(), c.clone()]));
        let f = Value::function(vec![(a.clone(), int(1)), (b.clone(), int(2))]);
        assert_eq!(f.permute(&swap), Value::function(vec![(b.clone(), int(1)), (a, int(2))]));
        // Composition: `rotate` after `swap` sends b to a, then a to b.
        let composed = rotate.compose(&swap);
        assert_eq!(composed.get("b"), "b");
        assert_eq!(composed.get("a"), "c");
        assert_eq!(composed.get("c"), "a");
    }
}
