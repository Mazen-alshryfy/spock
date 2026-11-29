//! Runs compiled code (RFD0004): a register machine over words.

use crate::{
    code::*,
    rt::{Arith, Error, Heap, Result, SetOp},
    split::{Enter, Splitter},
    word::Word,
};

/// What `Emit` hands a state to, with the action that made it: whether to keep going.
/// Where the VM hands each state it emits, with what made it. It returns whether to go on.
pub(crate) type Sink<'a, 's> = &'a mut dyn FnMut(&mut Heap<'s>, &[Word], Emitted) -> Result<bool>;

/// What made an emitted state.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Emitted {
    /// Where it was emitted: `code.sites[site]`.
    pub site: u32,
    /// Its position among `init`'s states, when `init` is split among workers; 0 otherwise.
    pub pos: u64,
}

/// How deep recursive calls may go before it is an error (RFD0001).
pub(crate) const MAX_DEPTH: usize = 100_000;

enum Source<'s> {
    Slice(&'s [Word]),
    /// Small integers from this one.
    Range(i64),
}

struct Iter<'s> {
    source: Source<'s>,
    n: usize,
    pos: usize,
}

impl Iter<'_> {
    fn empty() -> Self {
        Iter { source: Source::Range(0), n: 0, pos: 0 }
    }

    #[inline]
    fn next(&mut self) -> Option<Word> {
        if self.pos == self.n {
            return None;
        }
        let i = self.pos;
        self.pos += 1;
        Some(match &self.source {
            Source::Slice(words) => words[i],
            Source::Range(lo) => Word::small(lo + i as i64).expect("a small integer"),
        })
    }
}

/// A recursive call: where to return, and the caller's values its body overwrites.
struct Frame<'s> {
    func: u32,
    ret: usize,
    dst: Reg,
    regs: Vec<Word>,
    iters: Vec<Iter<'s>>,
    builders: Vec<Vec<Word>>,
}

pub(crate) struct Vm<'c, 's> {
    code: &'c Code,
    pub regs: Vec<Word>,
    iters: Vec<Iter<'s>>,
    builders: Vec<Vec<Word>>,
    stack: Vec<u32>,
    frames: Vec<Frame<'s>>,
    args: Vec<Word>,
    /// The state being built, or the next state of a step being checked.
    pub next: Vec<Word>,
    /// When running `init` on several workers: which of its units are this worker's.
    pub split: Option<Splitter<'c>>,
}

impl<'c, 's> Vm<'c, 's> {
    /// A machine for `code`, over states of `vars` words.
    pub fn new(code: &'c Code, vars: usize) -> Self {
        Vm {
            code,
            regs: vec![Word::FALSE; code.regs as usize],
            iters: (0..code.iters).map(|_| Iter::empty()).collect(),
            builders: vec![Vec::new(); code.builders as usize],
            stack: Vec::with_capacity(64),
            frames: Vec::new(),
            args: Vec::new(),
            next: vec![Word::FALSE; vars],
            split: None,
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
        let base = self.stack.len();
        let r = self.exec(heap, self.code.pos(entry.at), cur, emit, base);
        self.stack.truncate(base);
        self.frames.clear();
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
        self.run(heap, entry, cur, &mut |_, _, _| Ok(true))?;
        Ok(heap.as_bool(self.regs[entry.result as usize]))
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
            let at = pc;
            let inst = code.insts[pc];
            pc += 1;
            // An operation that fails reports where its instruction came from.
            macro_rules! tri {
                ($e:expr) => {
                    match $e {
                        Ok(v) => v,
                        Err(e) => return Err(e.at(code.spans[at])),
                    }
                };
            }
            match inst {
                Inst::Const { dst, w } => self.regs[dst as usize] = w,
                Inst::Move { dst, src } => self.regs[dst as usize] = self.regs[src as usize],
                Inst::LoadCur { dst, var } => self.regs[dst as usize] = cur[var as usize],
                Inst::LoadNext { dst, var } => self.regs[dst as usize] = self.next[var as usize],
                Inst::StoreNext { var, src } => self.next[var as usize] = self.regs[src as usize],
                Inst::Jump { to } => pc = to.0 as usize,
                Inst::Test { cond, when, to } => {
                    if (self.regs[cond as usize] == Word::TRUE) == when {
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
                Inst::Emit { mask, site } => {
                    let mut pos = 0;
                    if let Some(split) = &mut self.split {
                        match split.emit() {
                            Ok(p) => pos = p,
                            Err(Enter::Skip) => continue,
                            Err(_) => return Ok(false),
                        }
                    }
                    for &v in &code.masks[mask as usize] {
                        self.next[v as usize] = cur[v as usize];
                    }
                    if !tri!(emit(heap, &self.next, Emitted { site, pos })) {
                        return Ok(false);
                    }
                }
                Inst::Split { it, nested, skip } => {
                    if let Some(split) = &mut self.split {
                        match split.enter(self.iters[it as usize].n, nested) {
                            Enter::Run => {}
                            Enter::Skip => pc = skip.0 as usize,
                            Enter::Stop => return Ok(false),
                        }
                    }
                }
                Inst::Unsplit => {
                    if let Some(split) = &mut self.split {
                        split.leave();
                    }
                }
                Inst::Fail { message } => {
                    return Err(
                        Error::new(code.messages[message as usize].clone()).at(code.spans[at])
                    );
                }
                Inst::IterStart { it, src } => {
                    let words = heap.store.words(self.regs[src as usize]);
                    self.iters[it as usize] =
                        Iter { n: words.len(), source: Source::Slice(words), pos: 0 };
                }
                Inst::IterRange { it, lo, hi } => {
                    let (lo, hi) = (self.regs[lo as usize], self.regs[hi as usize]);
                    self.iters[it as usize] = match (lo.as_small(), hi.as_small()) {
                        (Some(l), Some(h)) => {
                            let n = if h < l { 0 } else { (h - l + 1) as usize };
                            Iter { source: Source::Range(l), n, pos: 0 }
                        }
                        _ => {
                            let set = tri!(heap.range(lo, hi));
                            let words = heap.store.words(set);
                            Iter { n: words.len(), source: Source::Slice(words), pos: 0 }
                        }
                    };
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
                    let w = tri!(build(heap, kind, &mut self.builders[b as usize]));
                    self.regs[dst as usize] = w;
                }
                Inst::Op1 { op, dst, a } => {
                    self.regs[dst as usize] = tri!(op1(heap, op, self.regs[a as usize]));
                }
                Inst::Op2 { op, dst, a, b } => {
                    let (a, b) = (self.regs[a as usize], self.regs[b as usize]);
                    self.regs[dst as usize] = tri!(op2(heap, op, a, b));
                }
                Inst::Op3 { op, dst, a, b, c } => {
                    let (a, b, c) =
                        (self.regs[a as usize], self.regs[b as usize], self.regs[c as usize]);
                    self.regs[dst as usize] = match op {
                        Op3::Put => heap.put(a, b, c),
                        Op3::SetIndex => tri!(heap.set_index(a, b, c)),
                        Op3::Slice => tri!(heap.slice(a, b, c)),
                    };
                }
                Inst::Field { dst, src, index } => {
                    self.regs[dst as usize] = heap.field(self.regs[src as usize], index);
                }
                Inst::SetField { dst, src, index, value } => {
                    let (t, v) = (self.regs[src as usize], self.regs[value as usize]);
                    self.regs[dst as usize] = heap.set_field(t, index, v);
                }
                Inst::Payload { dst, src, index } => {
                    self.regs[dst as usize] = heap.payload(self.regs[src as usize], index);
                }
                Inst::CallFn { func, args, dst } => {
                    if self.frames.len() >= MAX_DEPTH {
                        return Err(Error::new(format!(
                            "a recursion deeper than {MAX_DEPTH} calls"
                        ))
                        .at(code.spans[at]));
                    }
                    let f = &code.functions[func as usize];
                    self.args.clear();
                    for i in 0..f.params.len() {
                        self.args.push(self.regs[code.args[args as usize + i] as usize]);
                    }
                    let (r, i, b) = (f.regs, f.iters, f.builders);
                    let frame = Frame {
                        func,
                        ret: pc,
                        dst,
                        regs: self.regs[r.0 as usize..r.1 as usize].to_vec(),
                        iters: (i.0..i.1)
                            .map(|i| std::mem::replace(&mut self.iters[i as usize], Iter::empty()))
                            .collect(),
                        builders: (b.0..b.1)
                            .map(|b| std::mem::take(&mut self.builders[b as usize]))
                            .collect(),
                    };
                    self.frames.push(frame);
                    for (p, v) in f.params.iter().zip(&self.args) {
                        self.regs[*p as usize] = *v;
                    }
                    pc = code.pos(f.at);
                }
                Inst::RetFn { src } => {
                    let v = self.regs[src as usize];
                    let frame = self.frames.pop().expect("a frame");
                    let f = &code.functions[frame.func as usize];
                    let (r, i, b) = (f.regs, f.iters, f.builders);
                    self.regs[r.0 as usize..r.1 as usize].copy_from_slice(&frame.regs);
                    for (k, iter) in (i.0..i.1).zip(frame.iters) {
                        self.iters[k as usize] = iter;
                    }
                    for (k, builder) in (b.0..b.1).zip(frame.builders) {
                        self.builders[k as usize] = builder;
                    }
                    self.regs[frame.dst as usize] = v;
                    pc = frame.ret;
                }
                Inst::StackMark { dst } => {
                    self.regs[dst as usize] = Word::int(self.stack.len() as i32);
                }
                Inst::StackReset { src } => {
                    let depth = self.regs[src as usize].as_small().expect("a stack depth");
                    self.stack.truncate(depth as usize);
                }
            }
        }
    }
}

fn build(heap: &mut Heap, kind: Build, words: &mut Vec<Word>) -> Result<Word> {
    Ok(match kind {
        Build::Set => heap.set(words),
        Build::Seq => heap.seq(words),
        Build::Map => {
            let mut pairs: Vec<(Word, Word)> =
                words.as_chunks::<2>().0.iter().map(|p| (p[0], p[1])).collect();
            heap.map(&mut pairs)?
        }
        Build::SortedMap => heap.map_sorted(words),
        Build::Tuple => heap.tuple(words),
        Build::Data => heap.data(words[0], &words[1..]),
    })
}

fn op1(heap: &mut Heap, op: Op1, a: Word) -> Result<Word> {
    Ok(match op {
        Op1::Not => Word::bool(a != Word::TRUE),
        Op1::Neg => heap.neg(a)?,
        Op1::Len => heap.len(a),
        Op1::Keys => heap.keys(a),
        Op1::Head => heap.head(a)?,
        Op1::Tail => heap.tail(a)?,
        Op1::Elements => heap.elements(a),
        Op1::UnionAll => heap.union_all(a),
        Op1::Subsets => heap.subsets(a)?,
        Op1::Min => heap.min(a)?,
        Op1::Max => heap.max(a)?,
        Op1::CtorOf => heap.ctor_of(a),
    })
}

fn op2(heap: &mut Heap, op: Op2, a: Word, b: Word) -> Result<Word> {
    let arith = |heap: &mut Heap, op| heap.arith(op, a, b);
    Ok(match op {
        Op2::Eq => Word::bool(a == b),
        Op2::Ne => Word::bool(a != b),
        Op2::Lt => Word::bool(heap.as_int(a) < heap.as_int(b)),
        Op2::Le => Word::bool(heap.as_int(a) <= heap.as_int(b)),
        Op2::Gt => Word::bool(heap.as_int(a) > heap.as_int(b)),
        Op2::Ge => Word::bool(heap.as_int(a) >= heap.as_int(b)),
        Op2::Add => arith(heap, Arith::Add)?,
        Op2::Sub => arith(heap, Arith::Sub)?,
        Op2::Mul => arith(heap, Arith::Mul)?,
        Op2::Div => arith(heap, Arith::Div)?,
        Op2::Rem => arith(heap, Arith::Rem)?,
        Op2::Union => heap.set_op(SetOp::Union, a, b),
        Op2::Intersect => heap.set_op(SetOp::Intersect, a, b),
        Op2::Diff => heap.set_op(SetOp::Diff, a, b),
        Op2::In => Word::bool(heap.contains(b, a)),
        Op2::Subset => Word::bool(heap.subset(a, b)),
        Op2::Concat => heap.concat(a, b),
        Op2::Get => heap.get(a, b)?,
        Op2::HasKey => Word::bool(heap.has_key(a, b)),
        Op2::Remove => heap.remove(a, b),
        Op2::Index => heap.index(a, b)?,
        Op2::Push => heap.push(a, b),
        Op2::Range => heap.range(a, b)?,
        Op2::Maps => heap.maps(a, b)?,
    })
}
