//! Runs compiled code (RFD0004): a register machine over words.

use std::sync::Arc;

use spock_eval::{
    Cx, Env, EvalError, Interp,
    env::{Closure, FnClosure, OpVal, Slot, StateRef, StatesKey},
    ir::LocalId,
    value::Value,
};

use crate::{
    code::*,
    convert::Bridge,
    rt::{Heap, Result},
    store::{Kind, Store},
    word::{Tag, Word},
};

/// What `Emit` hands a state to: whether to keep going.
pub(crate) type Sink<'a, 's> = &'a mut dyn FnMut(&mut Heap<'s>, &[Word]) -> Result<bool>;

enum Source<'s> {
    Slice(&'s [Word]),
    Owned(Vec<Word>),
    Range(i32),
}

struct Iter<'s> {
    source: Source<'s>,
    n: usize,
    pos: usize,
    walk: bool,
    /// Every `stride`th word from `offset`: a function's values.
    stride: usize,
    offset: usize,
}

impl Iter<'_> {
    fn empty() -> Self {
        Iter { source: Source::Range(0), n: 0, pos: 0, walk: false, stride: 1, offset: 0 }
    }

    #[inline]
    fn next(&mut self) -> Option<Word> {
        if self.pos == self.n {
            return None;
        }
        let i = if self.walk && self.pos > 0 { self.n - self.pos } else { self.pos };
        self.pos += 1;
        let at = self.offset + i * self.stride;
        Some(match &self.source {
            Source::Slice(words) => words[at],
            Source::Owned(words) => words[at],
            Source::Range(lo) => Word::int(lo + i as i32),
        })
    }
}

pub(crate) struct Vm<'c, 's> {
    code: &'c Code,
    interp: &'c Interp,
    vars: usize,
    pub regs: Vec<Word>,
    iters: Vec<Iter<'s>>,
    builders: Vec<Vec<Word>>,
    cache: Vec<Word>,
    valid: Vec<bool>,
    stack: Vec<u32>,
    /// The state being built, or the next state of a step being checked.
    pub next: Vec<Word>,
    /// Names the current state for the interpreter's memos while leaves build a state from
    /// it, as the enumerator's does: what reads only the current state is computed once.
    cur_key: Option<StatesKey>,
    /// The current state as values, once a leaf needs it.
    cur_values: Option<Vec<Value>>,
    /// Conversions between words and values that leaves repeat.
    bridge: Bridge,
}

impl<'c, 's> Vm<'c, 's> {
    pub fn new(code: &'c Code, interp: &'c Interp) -> Self {
        let vars = interp.program.vars.len();
        Vm {
            code,
            interp,
            vars,
            regs: vec![Word::FALSE; code.regs as usize],
            iters: (0..code.iters).map(|_| Iter::empty()).collect(),
            builders: vec![Vec::new(); code.builders as usize],
            cache: vec![Word::FALSE; code.slots as usize],
            valid: vec![false; code.slots as usize],
            stack: Vec::with_capacity(64),
            next: vec![Word::FALSE; vars],
            cur_key: None,
            cur_values: None,
            bridge: Bridge::default(),
        }
    }

    /// Runs the code at `entry` in the current state `cur`. Returns `false` if `emit` stopped
    /// it.
    pub fn run(
        &mut self,
        heap: &mut Heap<'s>,
        entry: &Entry,
        cur: &[Word],
        emit: Sink<'_, 's>,
    ) -> Result<bool> {
        for slot in entry.slots.0..entry.slots.1 {
            self.valid[slot as usize] = false;
        }
        self.cur_key = Some(StatesKey::fresh());
        self.cur_values = None;
        let base = self.stack.len();
        let r = self.exec(heap, self.code.pos(entry.at), cur, emit, base);
        self.stack.truncate(base);
        r
    }

    /// Whether a check holds: in `cur`, or on the step from `cur` to `next`.
    pub fn holds(
        &mut self,
        heap: &mut Heap<'s>,
        entry: &Entry,
        cur: &[Word],
        next: Option<&[Word]>,
    ) -> Result<bool> {
        if let Some(next) = next {
            self.next.copy_from_slice(next);
        }
        self.run(heap, entry, cur, &mut |_, _| Ok(true))?;
        heap.as_bool(self.regs[entry.result as usize])
    }

    fn exec(
        &mut self,
        heap: &mut Heap<'s>,
        mut pc: usize,
        cur: &[Word],
        emit: Sink<'_, 's>,
        base: usize,
    ) -> Result<bool> {
        let code = self.code;
        loop {
            let inst = code.insts[pc];
            pc += 1;
            match inst {
                Inst::Const { dst, w } => self.regs[dst as usize] = w,
                Inst::Move { dst, src } => self.regs[dst as usize] = self.regs[src as usize],
                Inst::LoadCur { dst, var } => self.regs[dst as usize] = cur[var as usize],
                Inst::LoadNext { dst, var } => self.regs[dst as usize] = self.next[var as usize],
                Inst::StoreNext { var, src } => self.next[var as usize] = self.regs[src as usize],
                Inst::Jump { to } => pc = to.0 as usize,
                Inst::Test { cond, when, to } => {
                    let w = self.regs[cond as usize];
                    let b = match w.as_bool() {
                        Some(b) => b,
                        None => heap.as_bool(w)?,
                    };
                    if b == when {
                        pc = to.0 as usize;
                    }
                }
                Inst::Call { to } => {
                    self.stack.push(pc as u32);
                    pc = to.0 as usize;
                }
                Inst::Ret => {
                    if self.stack.len() == base {
                        return Ok(true);
                    }
                    pc = self.stack.pop().expect("a return address") as usize;
                }
                Inst::Emit { mask } => {
                    for &v in &code.masks[mask as usize] {
                        self.next[v as usize] = cur[v as usize];
                    }
                    if !emit(heap, &self.next)? {
                        return Ok(false);
                    }
                }
                Inst::Fail { message } => {
                    return Err(EvalError::new(code.messages[message as usize].clone()));
                }
                Inst::FailWith { template, value } => {
                    let shown = heap.show(self.regs[value as usize]);
                    return Err(EvalError::new(
                        code.messages[template as usize].replace("{}", &shown),
                    ));
                }
                Inst::IterStart { it, set, order } => {
                    self.iters[it as usize] = iter(heap, self.regs[set as usize], order)?;
                }
                Inst::IterNext { it, dst, done } => match self.iters[it as usize].next() {
                    Some(w) => self.regs[dst as usize] = w,
                    None => pc = done.0 as usize,
                },
                Inst::BuildStart { b } => self.builders[b as usize].clear(),
                Inst::BuildPush { b, src } => {
                    let w = self.regs[src as usize];
                    self.builders[b as usize].push(w);
                }
                Inst::BuildFinish { b, dst, kind } => {
                    let w = build(heap, kind, &mut self.builders[b as usize]);
                    self.regs[dst as usize] = w;
                }
                Inst::Op1 { op, dst, a } => {
                    self.regs[dst as usize] = op1(heap, op, self.regs[a as usize])?
                }
                Inst::Op2 { op, dst, a, b } => {
                    self.regs[dst as usize] =
                        op2(heap, op, self.regs[a as usize], self.regs[b as usize])?;
                }
                Inst::Op3 { op, dst, a, b, c } => {
                    let (a, b, c) =
                        (self.regs[a as usize], self.regs[b as usize], self.regs[c as usize]);
                    self.regs[dst as usize] = match op {
                        Op3::Except => heap.except(a, b, c)?,
                        Op3::SubSeq => heap.subseq(a, b, c)?,
                    };
                }
                Inst::Destructure { src, dst, n, template } => {
                    let w = self.regs[src as usize];
                    match w.tag() {
                        Tag::Seq if heap.store.words(w).len() == n as usize => {
                            let parts = heap.store.words(w);
                            self.regs[dst as usize..(dst + n) as usize].copy_from_slice(parts);
                        }
                        _ => {
                            let shown = heap.show(w);
                            return Err(EvalError::new(
                                code.messages[template as usize].replace("{}", &shown),
                            ));
                        }
                    }
                }
                Inst::CacheGet { slot, dst, hit } => {
                    if self.valid[slot as usize] {
                        self.regs[dst as usize] = self.cache[slot as usize];
                        pc = hit.0 as usize;
                    }
                }
                Inst::CacheSet { slot, src } => {
                    self.cache[slot as usize] = self.regs[src as usize];
                    self.valid[slot as usize] = true;
                }
                Inst::CacheClear { slot } => self.valid[slot as usize] = false,
                Inst::Leaf { leaf, dst } => self.regs[dst as usize] = self.leaf(heap, leaf, cur)?,
            }
        }
    }

    /// Evaluates a leaf with the interpreter: the bindings and states as values, the result
    /// as a word.
    fn leaf(&mut self, heap: &mut Heap<'s>, leaf: u32, cur: &[Word]) -> Result<Word> {
        let code = self.code;
        let leaf = &code.leaves[leaf as usize];
        let store = heap.store;
        let env = self.env(store, &leaf.locals);
        let all = if self.vars == 64 { u64::MAX } else { (1u64 << self.vars) - 1 };
        if leaf.cur == Src::Cur && self.cur_values.is_none() {
            let values = cur.iter().map(|w| self.bridge.value(store, *w)).collect();
            self.cur_values = Some(values);
        }
        let next = |vm: &mut Self, src: Src| -> (Option<Vec<Value>>, Option<Vec<Option<Value>>>) {
            match src {
                Src::None | Src::Cur => (None, None),
                Src::Next(m) if m == all => {
                    (Some((0..vm.vars).map(|i| vm.bridge.value(store, vm.next[i])).collect()), None)
                }
                Src::Next(m) => (
                    None,
                    Some(
                        (0..vm.vars)
                            .map(|i| {
                                (m & (1 << i) != 0).then(|| vm.bridge.value(store, vm.next[i]))
                            })
                            .collect(),
                    ),
                ),
            }
        };
        let (cur_full, cur_partial) = next(self, leaf.cur);
        let (next_full, next_partial) = next(self, leaf.next);
        let shared = |src: Src| (src == Src::Cur).then_some(self.cur_values.as_deref()).flatten();
        let c = state_ref(shared(leaf.cur), &cur_full, &cur_partial);
        let n = state_ref(shared(leaf.next), &next_full, &next_partial);
        let cx = match (c, n) {
            (StateRef::None, StateRef::None) => Cx::CONSTANT,
            (StateRef::Full(c), StateRef::None) => Cx::state(c),
            (StateRef::Full(c), StateRef::Full(n)) => Cx::step(c, n),
            // Building the next state from a complete current one.
            (StateRef::Full(c), n) => Cx::building(StateRef::Full(c), n, self.cur_key),
            // Building an initial state, where nothing is remembered.
            (c, n) => Cx::building(c, n, None),
        };
        let v = self.interp.eval(leaf.expr, &env, cx)?;
        self.bridge.word(heap, &v)
    }

    fn env(&mut self, store: &Store, recipes: &[(LocalId, Recipe)]) -> Env {
        let mut env = Env::default();
        for (id, recipe) in recipes {
            let slot = self.slot(store, recipe);
            env = env.push(*id, slot);
        }
        env
    }

    fn slot(&mut self, store: &Store, recipe: &Recipe) -> Slot {
        match recipe {
            Recipe::Reg(r) => Slot::Value(self.bridge.value(store, self.regs[*r as usize])),
            Recipe::Const(w) => Slot::Value(self.bridge.value(store, *w)),
            Recipe::Thunk { cached: Some(slot), .. } if self.valid[*slot as usize] => {
                Slot::Value(self.bridge.value(store, self.cache[*slot as usize]))
            }
            Recipe::Thunk { expr, env, .. } => Slot::thunk(expr, self.env(store, env)),
            Recipe::User(op, leading) => Slot::Op(OpVal::User {
                op: *op,
                leading: leading.iter().map(|r| self.slot(store, r)).collect::<Vec<_>>().into(),
            }),
            Recipe::Builtin(b) => Slot::Op(OpVal::Builtin(*b)),
            Recipe::Closure { params, body, self_id, env } => {
                Slot::Op(OpVal::Closure(Arc::new(Closure {
                    params,
                    body,
                    env: self.env(store, env),
                    self_id: *self_id,
                })))
            }
            Recipe::FnDef { binders, recursive, body, self_id, env } => {
                Slot::FnDef(Arc::new(FnClosure {
                    binders,
                    recursive: *recursive,
                    body,
                    env: self.env(store, env),
                    self_id: *self_id,
                    memo: Default::default(),
                }))
            }
        }
    }
}

fn state_ref<'a>(
    shared: Option<&'a [Value]>,
    full: &'a Option<Vec<Value>>,
    partial: &'a Option<Vec<Option<Value>>>,
) -> StateRef<'a> {
    match (shared, full, partial) {
        (Some(shared), _, _) => StateRef::Full(shared),
        (_, Some(full), _) => StateRef::Full(full),
        (_, _, Some(partial)) => StateRef::Partial(partial),
        _ => StateRef::None,
    }
}

fn iter<'s>(heap: &mut Heap<'s>, w: Word, order: Order) -> Result<Iter<'s>> {
    let walk = order == Order::Walk;
    let slice = |words: &'s [Word]| Iter {
        n: words.len(),
        source: Source::Slice(words),
        pos: 0,
        walk,
        stride: 1,
        offset: 0,
    };
    match w.tag() {
        Tag::Set | Tag::Seq => Ok(slice(heap.store.words(w))),
        Tag::Record | Tag::Fcn if order == Order::Values => {
            let words = heap.store.words(w);
            Ok(Iter {
                n: words.len() / 2,
                source: Source::Slice(words),
                pos: 0,
                walk,
                stride: 2,
                offset: 1,
            })
        }
        Tag::Lazy if heap.store.get(w).0 == Kind::Interval => {
            let p = heap.store.words(w);
            let (lo, hi) = (p[0].as_int().unwrap(), p[1].as_int().unwrap());
            let n = if hi < lo { 0 } else { (i64::from(hi) - i64::from(lo) + 1) as usize };
            Ok(Iter { source: Source::Range(lo), n, pos: 0, walk, stride: 1, offset: 0 })
        }
        _ => {
            let elements = heap.elements(w)?.to_vec();
            Ok(Iter {
                n: elements.len(),
                source: Source::Owned(elements),
                pos: 0,
                walk,
                stride: 1,
                offset: 0,
            })
        }
    }
}

fn build(heap: &mut Heap, kind: Build, words: &mut Vec<Word>) -> Word {
    match kind {
        Build::Set => heap.set_in_place(words),
        Build::SortedSet => heap.set_sorted(words),
        Build::Seq => heap.seq(words),
        Build::Function => {
            let pairs = words.as_chunks::<2>().0.iter().map(|p| (p[0], p[1])).collect();
            heap.function(pairs)
        }
        Build::Product => heap.lazy(Kind::Product, words),
        Build::Records => heap.lazy(Kind::Records, words),
    }
}

fn op1(heap: &mut Heap, op: Op1, a: Word) -> Result<Word> {
    Ok(match op {
        Op1::Not => Word::bool(!heap.as_bool(a)?),
        Op1::Neg => {
            let n = heap.as_int(a)?;
            Word::int(n.checked_neg().ok_or_else(|| EvalError::new("integer overflow in -"))?)
        }
        Op1::Normalize => heap.normalize(a)?,
        Op1::Elems => match a.tag() {
            Tag::Set => a,
            Tag::Lazy if heap.store.get(a).0 == Kind::Interval => a,
            Tag::Lazy => heap.normalize(a)?,
            _ => {
                return Err(EvalError::new(format!(
                    "expected a set, found {}: {}",
                    heap.kind_name(a),
                    heap.show(a)
                )));
            }
        },
        Op1::Domain => heap.domain(a)?,
        Op1::Cardinality => Word::int(heap.cardinality(a)? as i32),
        Op1::IsFiniteSet => Word::bool(heap.is_finite(a)?),
        Op1::IsEnumerated => Word::bool(heap.is_enumerated(a)),
        Op1::IsSet => Word::bool(heap.is_set(a)),
        Op1::IsFunction => Word::bool(heap.is_function(a)),
        Op1::TupleLen => match a.tag() {
            Tag::Seq => Word::int(heap.store.words(a).len() as i32),
            _ => Word::int(-1),
        },
        Op1::RecordLen => match a.tag() {
            Tag::Record => Word::int((heap.store.words(a).len() / 2) as i32),
            _ => Word::int(-1),
        },
        Op1::BigUnion => heap.big_union(a)?,
        Op1::Powerset => heap.lazy(Kind::Subset, &[a]),
        Op1::Seqs => heap.lazy(Kind::Seqs, &[a]),
        Op1::Len => Word::int(heap.as_seq(a)?.len() as i32),
        Op1::Head => heap.head(a)?,
        Op1::Tail => heap.tail(a)?,
        Op1::Permutations => heap.permutations(a)?,
        Op1::ToString => Word::str(&heap.show(a)),
        Op1::PrintT => {
            eprintln!("{}", heap.show(a));
            Word::TRUE
        }
        Op1::RandomElement => match heap.elements(a)?.first() {
            Some(first) => *first,
            None => return Err(EvalError::new("RandomElement of the empty set")),
        },
        Op1::RequireFunction => {
            if !heap.is_function(a) {
                return Err(EvalError::new(format!(
                    "EXCEPT on {}: {}",
                    heap.kind_name(a),
                    heap.show(a)
                )));
            }
            a
        }
        Op1::JavaTime => {
            let now = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap_or_default();
            Word::int(now.as_secs() as i32)
        }
    })
}

fn op2(heap: &mut Heap, op: Op2, a: Word, b: Word) -> Result<Word> {
    Ok(match op {
        Op2::Eq => Word::bool(heap.equal(a, b)?),
        Op2::Neq => Word::bool(!heap.equal(a, b)?),
        Op2::Equiv => Word::bool(heap.as_bool(a)? == heap.as_bool(b)?),
        Op2::Arith(op) => heap.arith(op, a, b)?,
        Op2::Lt => Word::bool(heap.as_int(a)? < heap.as_int(b)?),
        Op2::Gt => Word::bool(heap.as_int(a)? > heap.as_int(b)?),
        Op2::Le => Word::bool(heap.as_int(a)? <= heap.as_int(b)?),
        Op2::Ge => Word::bool(heap.as_int(a)? >= heap.as_int(b)?),
        Op2::In => Word::bool(heap.contains(b, a)?),
        Op2::ElemAt => {
            let i = b.as_int().expect("an index") as usize;
            match a.tag() {
                Tag::Set => heap.store.words(a)[i],
                _ => Word::int(heap.store.words(a)[0].as_int().expect("an interval") + i as i32),
            }
        }
        Op2::Subseteq => Word::bool(heap.subseteq(a, b)?),
        Op2::Set(op) => heap.set_op(op, a, b)?,
        Op2::Apply => heap.apply(a, b)?,
        Op2::InDomain => Word::bool(heap.in_domain(a, b)),
        Op2::Range => {
            let (lo, hi) = (heap.as_int(a)?, heap.as_int(b)?);
            heap.interval(lo, hi)
        }
        Op2::Append => heap.append(a, b)?,
        Op2::Concat => heap.concat(a, b)?,
        Op2::SingletonFn => {
            let (k, v) = (heap.normalize(a)?, heap.normalize(b)?);
            heap.function(vec![(k, v)])
        }
        Op2::MergeFn => heap.merge_fn(a, b)?,
        Op2::Functions => heap.lazy(Kind::Functions, &[a, b]),
        Op2::Print => {
            eprintln!("{}", heap.show(a));
            b
        }
        Op2::Assert => {
            if !heap.as_bool(a)? {
                return Err(EvalError::new(format!("assertion failed: {}", heap.show(b))));
            }
            Word::TRUE
        }
    })
}
