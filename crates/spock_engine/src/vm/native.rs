//! Machine code for the bytecode, by Cranelift (RFD0004, slice 5).
//!
//! The whole of a model's code becomes one function, which starts at any entry the search
//! runs and returns where the VM's `exec` would. Each instruction a jump can reach starts a
//! block, so nothing dispatches on instructions. Registers live where the VM keeps them, in
//! its register file, so the code and the runtime share them. Moves, constants, the state's
//! slots, tests, equality and the arithmetic and comparisons of small integers are machine
//! code. Everything else calls a helper below, which does what `exec` does with the VM's own
//! state and the runtime.
//!
//! A subroutine's return goes back through a jump table over the places a `Call` or a
//! `CallFn` returns to, numbered densely, and so does the start of a run: the VM's stack holds
//! those numbers, not instruction indexes, while machine code runs.
//!
//! Helpers never unwind into machine code: a panic is caught, kept, and raised again once the
//! code has returned, so the search reports it as it reports any panic.

use std::{
    any::Any,
    ffi::c_void,
    panic::{AssertUnwindSafe, catch_unwind},
};

use cranelift_codegen::{
    Context,
    ir::{
        AbiParam, Block, BlockArg, FuncRef, InstBuilder, JumpTableData, MemFlagsData, Value,
        condcodes::IntCC, types::I64,
    },
    settings::{self, Configurable},
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{FuncId, Linkage, Module, default_libcall_names};

use super::{Emitted, Frame, Iter, MAX_DEPTH, Sink, Source, Vm, build, op1, op2};
use crate::{
    code::*,
    rt::{Error, Heap, Result},
    split::Enter,
    word::Word,
};

/// What a run returns: what `exec` returns, or that a helper failed or panicked.
const RETURNED: i64 = 0;
const STOPPED: i64 = 1;
const FAILED: i64 = -1;
const PANICKED: i64 = -2;

/// What machine code and its helpers share during a run. The code reads the first three
/// fields at fixed offsets.
#[repr(C)]
struct Ctx {
    regs: *mut Word,
    cur: *const Word,
    next: *mut Word,
    cur_len: usize,
    /// The VM, the heap and the sink of the run, with their lifetimes erased: a helper uses
    /// them only while the run lasts.
    vm: *mut c_void,
    heap: *mut c_void,
    emit: *mut c_void,
    /// The subroutine stack's depth when the run began.
    base: usize,
    error: Option<Error>,
    panic: Option<Box<dyn Any + Send>>,
}

const REGS: i32 = 0;
const CUR: i32 = 8;
const NEXT: i32 = 16;

/// A model's machine code.
pub(crate) struct Native {
    module: Option<JITModule>,
    func: extern "C" fn(*mut Ctx, i64) -> i64,
    /// The number each instruction a run may start at is dispatched by, or `u32::MAX`.
    ids: Vec<u32>,
}

// SAFETY: the code is finished and never written again; any number of threads may run it,
// each with its own VM. The module is only dropped, with the `Native`.
unsafe impl Send for Native {}
unsafe impl Sync for Native {}

impl Drop for Native {
    fn drop(&mut self) {
        if let Some(module) = self.module.take() {
            // SAFETY: nothing runs the code once the `Native` goes.
            unsafe { module.free_memory() };
        }
    }
}

impl Native {
    /// Machine code for `code`, which runs start at `entries`, instruction indexes.
    pub(crate) fn compile(code: &Code, entries: &[usize]) -> std::result::Result<Native, String> {
        let mut flags = settings::builder();
        flags.set("opt_level", "speed").map_err(|e| e.to_string())?;
        let isa = cranelift_native::builder()
            .map_err(|e| e.to_string())?
            .finish(settings::Flags::new(flags))
            .map_err(|e| e.to_string())?;
        let mut jit = JITBuilder::with_isa(isa, default_libcall_names());
        for (name, ptr, _) in HELPERS {
            jit.symbol(*name, *ptr);
        }
        let mut module = JITModule::new(jit);
        let ptr = module.target_config().pointer_type();
        let mut helpers = Vec::with_capacity(HELPERS.len());
        for (name, _, params) in HELPERS {
            let mut sig = module.make_signature();
            sig.params.push(AbiParam::new(ptr));
            sig.params.extend((0..*params).map(|_| AbiParam::new(I64)));
            sig.returns.push(AbiParam::new(I64));
            helpers.push(
                module.declare_function(name, Linkage::Import, &sig).map_err(|e| e.to_string())?,
            );
        }
        let mut sig = module.make_signature();
        sig.params.push(AbiParam::new(ptr));
        sig.params.push(AbiParam::new(I64));
        sig.returns.push(AbiParam::new(I64));
        let id = module
            .declare_function("spock_code", Linkage::Local, &sig)
            .map_err(|e| e.to_string())?;
        let mut ctx = module.make_context();
        ctx.func.signature = sig;
        let ids = translate(&mut module, &mut ctx, code, entries, &helpers);
        module.define_function(id, &mut ctx).map_err(|e| format!("{e:?}"))?;
        module.finalize_definitions().map_err(|e| e.to_string())?;
        let code_ptr = module.get_finalized_function(id);
        // SAFETY: the function was declared with this signature.
        let func = unsafe {
            std::mem::transmute::<*const u8, extern "C" fn(*mut Ctx, i64) -> i64>(code_ptr)
        };
        Ok(Native { module: Some(module), func, ids })
    }

    /// Runs the code from instruction `pc`, as `Vm::exec` does.
    pub(super) fn run<'c, 's>(
        &self,
        vm: &mut Vm<'c, 's>,
        heap: &mut Heap<'s>,
        pc: usize,
        cur: &[Word],
        mut emit: Sink<'_, 's>,
        base: usize,
    ) -> Result<bool> {
        let id = self.ids[pc];
        assert_ne!(id, u32::MAX, "machine code doesn't start at instruction {pc}");
        let mut ctx = Ctx {
            regs: vm.regs.as_mut_ptr(),
            cur: cur.as_ptr(),
            next: vm.next.as_mut_ptr(),
            cur_len: cur.len(),
            vm: std::ptr::from_mut(vm).cast(),
            heap: std::ptr::from_mut(heap).cast(),
            emit: std::ptr::from_mut(&mut emit).cast(),
            base,
            error: None,
            panic: None,
        };
        let r = (self.func)(&mut ctx, i64::from(id));
        if let Some(panic) = ctx.panic.take() {
            std::panic::resume_unwind(panic);
        }
        match r {
            RETURNED => Ok(true),
            STOPPED => Ok(false),
            FAILED => Err(ctx.error.take().expect("a failed helper's error")),
            other => unreachable!("machine code returned {other}"),
        }
    }
}

/// The places a run may start or a return may go: entries, and the instruction after each
/// `Call` and `CallFn`. Each gets a number, in order.
fn dispatched(code: &Code, entries: &[usize]) -> Vec<u32> {
    let mut ids = vec![u32::MAX; code.insts.len() + 1];
    let mut n = 0;
    let mut add = |pc: usize, ids: &mut Vec<u32>| {
        if ids[pc] == u32::MAX {
            ids[pc] = n;
            n += 1;
        }
    };
    for &pc in entries {
        add(pc, &mut ids);
    }
    for (pc, inst) in code.insts.iter().enumerate() {
        if matches!(inst, Inst::Call { .. } | Inst::CallFn { .. }) {
            add(pc + 1, &mut ids);
        }
    }
    ids
}

/// The instructions that start a block: those a jump, a return or a run can reach, and those
/// after a branch.
fn leaders(code: &Code, ids: &[u32]) -> Vec<bool> {
    let n = code.insts.len();
    let mut lead = vec![false; n + 1];
    lead[0] = true;
    for (pc, id) in ids.iter().enumerate() {
        lead[pc] |= *id != u32::MAX;
    }
    for f in &code.functions {
        lead[code.pos(f.at)] = true;
    }
    for (pc, inst) in code.insts.iter().enumerate() {
        let target = match *inst {
            Inst::Jump { to } | Inst::Test { to, .. } | Inst::Call { to } => Some(to),
            Inst::IterNext { done, .. } => Some(done),
            Inst::Cached { to, .. } => Some(to),
            Inst::Split { skip, .. } => Some(skip),
            _ => None,
        };
        if let Some(to) = target {
            lead[to.0 as usize] = true;
            lead[pc + 1] = true;
        }
        if matches!(inst, Inst::Ret | Inst::RetFn { .. } | Inst::Fail { .. } | Inst::CallFn { .. })
        {
            lead[pc + 1] = true;
        }
    }
    lead
}

struct Gen<'f, 'c> {
    b: FunctionBuilder<'f>,
    code: &'c Code,
    blocks: Vec<Option<Block>>,
    helpers: Vec<FuncRef>,
    ctx: Value,
    regs: Value,
    cur: Value,
    next: Value,
    exit: Block,
    dispatch: Block,
    /// Each instruction's dispatch number, or `u32::MAX`.
    ids: Vec<u32>,
}

fn translate(
    module: &mut JITModule,
    ctx: &mut Context,
    code: &Code,
    entries: &[usize],
    helper_ids: &[FuncId],
) -> Vec<u32> {
    let ids = dispatched(code, entries);
    let lead = leaders(code, &ids);
    let mut fctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
    let helpers = helper_ids.iter().map(|id| module.declare_func_in_func(*id, b.func)).collect();
    let start = b.create_block();
    b.append_block_params_for_function_params(start);
    let exit = b.create_block();
    b.append_block_param(exit, I64);
    let dispatch = b.create_block();
    b.append_block_param(dispatch, I64);
    let blocks = lead.iter().map(|l| l.then(|| b.create_block())).collect();
    b.switch_to_block(start);
    let ctx_v = b.block_params(start)[0];
    let first = b.block_params(start)[1];
    let flags = MemFlagsData::trusted();
    let regs = b.ins().load(I64, flags, ctx_v, REGS);
    let cur = b.ins().load(I64, flags, ctx_v, CUR);
    let next = b.ins().load(I64, flags, ctx_v, NEXT);
    b.ins().jump(dispatch, &[BlockArg::Value(first)]);
    let mut g = Gen {
        b,
        code,
        blocks,
        helpers,
        ctx: ctx_v,
        regs,
        cur,
        next,
        exit,
        dispatch,
        ids: ids.clone(),
    };
    g.exit_block();
    g.dispatch_block(&ids);
    let mut open = false;
    for (pc, inst) in code.insts.iter().enumerate() {
        if let Some(block) = g.blocks[pc] {
            if open {
                g.b.ins().jump(block, &[]);
            }
            g.b.switch_to_block(block);
            open = true;
        }
        if !open {
            // Unreachable: nothing jumps here, and the instruction before doesn't go on.
            continue;
        }
        open = g.inst(pc, *inst);
    }
    if open {
        // The code ends without a return: nothing runs past it in a finished program.
        g.b.ins().trap(cranelift_codegen::ir::TrapCode::unwrap_user(1));
    }
    if let Some(block) = g.blocks[code.insts.len()] {
        g.b.switch_to_block(block);
        g.b.ins().trap(cranelift_codegen::ir::TrapCode::unwrap_user(1));
    }
    g.b.seal_all_blocks();
    g.b.finalize(module.target_config());
    ids
}

impl Gen<'_, '_> {
    fn exit_block(&mut self) {
        self.b.switch_to_block(self.exit);
        let r = self.b.block_params(self.exit)[0];
        self.b.ins().return_(&[r]);
    }

    fn dispatch_block(&mut self, ids: &[u32]) {
        self.b.switch_to_block(self.dispatch);
        let id = self.b.block_params(self.dispatch)[0];
        let mut targets: Vec<(u32, usize)> = ids
            .iter()
            .enumerate()
            .filter(|(_, id)| **id != u32::MAX)
            .map(|(pc, id)| (*id, pc))
            .collect();
        targets.sort_unstable();
        let bad = self.b.create_block();
        let calls: Vec<_> = targets
            .iter()
            .map(|(_, pc)| {
                let block = self.blocks[*pc].expect("a dispatched instruction starts a block");
                self.b.func.dfg.block_call(block, &[])
            })
            .collect();
        let default = self.b.func.dfg.block_call(bad, &[]);
        let table = self.b.create_jump_table(JumpTableData::new(default, &calls));
        let index = self.b.ins().ireduce(cranelift_codegen::ir::types::I32, id);
        self.b.ins().br_table(index, table);
        self.b.switch_to_block(bad);
        self.b.ins().trap(cranelift_codegen::ir::TrapCode::unwrap_user(2));
    }

    fn block(&self, pc: u32) -> Block {
        self.blocks[pc as usize].expect("a jump target starts a block")
    }

    fn load(&mut self, base: Value, slot: u32) -> Value {
        self.b.ins().load(I64, MemFlagsData::trusted(), base, (slot * 8) as i32)
    }

    fn reg(&mut self, r: Reg) -> Value {
        self.load(self.regs, r)
    }

    fn set(&mut self, r: Reg, v: Value) {
        self.b.ins().store(MemFlagsData::trusted(), v, self.regs, (r * 8) as i32);
    }

    fn imm(&mut self, n: impl Into<i64>) -> Value {
        self.b.ins().iconst(I64, n.into())
    }

    /// Calls helper `h` with the context and `args`, returning its result.
    fn call(&mut self, h: H, args: &[i64]) -> Value {
        let mut vals = vec![self.ctx];
        for a in args {
            vals.push(self.imm(*a));
        }
        let call = self.b.ins().call(self.helpers[h as usize], &vals);
        self.b.inst_results(call)[0]
    }

    /// Leaves the run with `r` if it is negative: a helper failed or panicked.
    fn check(&mut self, r: Value) {
        let cont = self.b.create_block();
        let bad = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, r, 0);
        self.b.ins().brif(bad, self.exit, &[BlockArg::Value(r)], cont, &[]);
        self.b.switch_to_block(cont);
    }

    /// Calls a helper that may fail, and leaves the run if it did.
    fn fallible(&mut self, h: H, args: &[i64]) -> Value {
        let r = self.call(h, args);
        self.check(r);
        r
    }

    fn bool_word(&mut self, cond: Value) -> Value {
        self.b.ins().uextend(I64, cond)
    }

    /// Whether `w` is a small integer, its tag `Int`.
    fn is_small(&mut self, w: Value) -> Value {
        let tag = self.b.ins().ushr_imm_u(w, 56);
        self.b.ins().icmp_imm_s(IntCC::Equal, tag, crate::word::Tag::Int as i64)
    }

    /// The integer in a small integer's payload.
    fn small(&mut self, w: Value) -> Value {
        let up = self.b.ins().ishl_imm_u(w, 8);
        self.b.ins().sshr_imm_u(up, 8)
    }

    /// Translates the instruction at `pc`. Returns whether the code goes on to the next one.
    fn inst(&mut self, pc: usize, inst: Inst) -> bool {
        let at = pc as i64;
        let r = |reg: Reg| i64::from(reg);
        match inst {
            Inst::Const { dst, w } => {
                let v = self.imm(w.raw() as i64);
                self.set(dst, v);
            }
            Inst::Move { dst, src } => {
                let v = self.reg(src);
                self.set(dst, v);
            }
            Inst::LoadCur { dst, var } => {
                let v = self.load(self.cur, var);
                self.set(dst, v);
            }
            Inst::LoadNext { dst, var } => {
                let v = self.load(self.next, var);
                self.set(dst, v);
            }
            Inst::StoreNext { var, src } => {
                let v = self.reg(src);
                self.b.ins().store(MemFlagsData::trusted(), v, self.next, (var * 8) as i32);
            }
            Inst::Fresh => {
                self.call(H::Fresh, &[]);
            }
            Inst::GetSlot { dst, src, field, key } => {
                self.fallible(H::GetSlot, &[r(dst), src as i64, field.into(), r(key), at]);
            }
            Inst::HasSlot { dst, src, field, key } => {
                self.call(H::HasSlot, &[r(dst), src as i64, field.into(), r(key)]);
            }
            Inst::PutSlot { field, key, src } => {
                self.call(H::PutSlot, &[field.into(), r(key), r(src)]);
            }
            Inst::LoadField { dst, src, field } => {
                self.call(H::LoadField, &[r(dst), src as i64, field.into()]);
            }
            Inst::StoreField { field, src } => {
                self.call(H::StoreField, &[field.into(), r(src)]);
            }
            Inst::CopyField { field } => {
                self.call(H::CopyField, &[field.into()]);
            }
            Inst::Jump { to } => {
                let block = self.block(to.0);
                self.b.ins().jump(block, &[]);
                return false;
            }
            Inst::Test { cond, when, to } => {
                let c = self.reg(cond);
                let is_true = self.b.ins().icmp_imm_s(IntCC::Equal, c, Word::TRUE.raw() as i64);
                let (target, fall) = (self.block(to.0), self.block(pc as u32 + 1));
                if when {
                    self.b.ins().brif(is_true, target, &[], fall, &[]);
                } else {
                    self.b.ins().brif(is_true, fall, &[], target, &[]);
                }
                return false;
            }
            Inst::Call { to } => {
                let ret = self.code_id(pc + 1);
                self.call(H::Push, &[ret]);
                let block = self.block(to.0);
                self.b.ins().jump(block, &[]);
                return false;
            }
            Inst::Ret => {
                let id = self.call(H::Ret, &[]);
                let done = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, id, 0);
                let ret = self.imm(RETURNED);
                self.b.ins().brif(
                    done,
                    self.exit,
                    &[BlockArg::Value(ret)],
                    self.dispatch,
                    &[BlockArg::Value(id)],
                );
                return false;
            }
            Inst::Emit { mask, site } => {
                let s = self.fallible(H::Emit, &[mask.into(), site.into(), at]);
                let cont = self.b.create_block();
                let stop = self.b.ins().icmp_imm_s(IntCC::Equal, s, STOPPED);
                self.b.ins().brif(stop, self.exit, &[BlockArg::Value(s)], cont, &[]);
                self.b.switch_to_block(cont);
            }
            Inst::Split { it, nested, skip } => {
                let s = self.call(H::Split, &[it.into(), nested.into()]);
                let (run, not_run) = (self.b.create_block(), self.b.create_block());
                let go = self.b.ins().icmp_imm_s(IntCC::Equal, s, 0);
                self.b.ins().brif(go, run, &[], not_run, &[]);
                self.b.switch_to_block(not_run);
                let skips = self.b.ins().icmp_imm_s(IntCC::Equal, s, 1);
                let stopped = self.imm(STOPPED);
                let skip = self.block(skip.0);
                self.b.ins().brif(skips, skip, &[], self.exit, &[BlockArg::Value(stopped)]);
                self.b.switch_to_block(run);
            }
            Inst::Unsplit => {
                self.call(H::Unsplit, &[]);
            }
            Inst::Fail { message } => {
                let s = self.call(H::Fail, &[message.into(), at]);
                self.b.ins().jump(self.exit, &[BlockArg::Value(s)]);
                return false;
            }
            Inst::IterStart { it, src } => {
                self.call(H::IterStart, &[it.into(), r(src)]);
            }
            Inst::IterRange { it, lo, hi } => {
                self.fallible(H::IterRange, &[it.into(), r(lo), r(hi), at]);
            }
            Inst::IterNext { it, dst, done } => {
                let s = self.call(H::IterNext, &[it.into(), r(dst)]);
                let finished = self.b.ins().icmp_imm_s(IntCC::Equal, s, 1);
                let (target, fall) = (self.block(done.0), self.block(pc as u32 + 1));
                self.b.ins().brif(finished, target, &[], fall, &[]);
                return false;
            }
            Inst::Cached { epoch, it, to } => {
                let s = self.call(H::Cached, &[r(epoch), it.into()]);
                let hit = self.b.ins().icmp_imm_s(IntCC::Equal, s, 1);
                let (target, fall) = (self.block(to.0), self.block(pc as u32 + 1));
                self.b.ins().brif(hit, target, &[], fall, &[]);
                return false;
            }
            Inst::Cache { dst, src, epoch, it } => {
                self.call(H::Cache, &[r(dst), r(src), r(epoch), it.into()]);
            }
            Inst::BuildStart { b } => {
                self.call(H::BuildStart, &[b.into()]);
            }
            Inst::BuildPush { b, src } => {
                self.call(H::BuildPush, &[b.into(), r(src)]);
            }
            Inst::BuildFinish { b, dst, kind } => {
                self.fallible(H::BuildFinish, &[b.into(), r(dst), kind as i64, at]);
            }
            Inst::Op1 { op: Op1::Not, dst, a } => {
                let v = self.reg(a);
                let c = self.b.ins().icmp_imm_s(IntCC::NotEqual, v, Word::TRUE.raw() as i64);
                let w = self.bool_word(c);
                self.set(dst, w);
            }
            Inst::Op1 { op, dst, a } => {
                self.fallible(H::Op1, &[op as i64, r(dst), r(a), at]);
            }
            Inst::Op2 { op: op @ (Op2::Eq | Op2::Ne), dst, a, b } => {
                let (x, y) = (self.reg(a), self.reg(b));
                let cc = if op == Op2::Eq { IntCC::Equal } else { IntCC::NotEqual };
                let c = self.b.ins().icmp(cc, x, y);
                let w = self.bool_word(c);
                self.set(dst, w);
            }
            Inst::Op2 {
                op: op @ (Op2::Lt | Op2::Le | Op2::Gt | Op2::Ge | Op2::Add | Op2::Sub),
                dst,
                a,
                b,
            } => self.small_op(op, dst, a, b, at),
            Inst::Op2 { op, dst, a, b } => {
                self.fallible(H::Op2, &[op as i64, r(dst), r(a), r(b), at]);
            }
            Inst::Op3 { op, dst, a, b, c } => {
                self.fallible(H::Op3, &[op as i64, r(dst), r(a), r(b), r(c), at]);
            }
            Inst::Field { dst, src, index } => {
                self.call(H::Field, &[r(dst), r(src), index.into()]);
            }
            Inst::SetField { dst, src, index, value } => {
                self.call(H::SetField, &[r(dst), r(src), index.into(), r(value)]);
            }
            Inst::Payload { dst, src, index } => {
                self.call(H::Payload, &[r(dst), r(src), index.into()]);
            }
            Inst::CallFn { func, args, dst } => {
                let ret = self.code_id(pc + 1);
                self.fallible(H::CallFn, &[func.into(), args.into(), r(dst), ret, at]);
                let block = self.block(self.code.pos(self.code.functions[func as usize].at) as u32);
                self.b.ins().jump(block, &[]);
                return false;
            }
            Inst::RetFn { src } => {
                let id = self.call(H::RetFn, &[r(src)]);
                self.b.ins().jump(self.dispatch, &[BlockArg::Value(id)]);
                return false;
            }
            Inst::StackMark { dst } => {
                self.call(H::StackMark, &[r(dst)]);
            }
            Inst::StackReset { src } => {
                self.call(H::StackReset, &[r(src)]);
            }
        }
        true
    }

    /// The number a return to instruction `pc` dispatches by.
    fn code_id(&self, pc: usize) -> i64 {
        let id = self.ids[pc];
        debug_assert_ne!(id, u32::MAX, "a return site has a dispatch number");
        i64::from(id)
    }

    /// A comparison or a sum of two words: machine code when both are small integers and a
    /// sum stays small, the runtime otherwise.
    fn small_op(&mut self, op: Op2, dst: Reg, a: Reg, b: Reg, at: i64) {
        let (x, y) = (self.reg(a), self.reg(b));
        let (sx, sy) = (self.is_small(x), self.is_small(y));
        let both = self.b.ins().band(sx, sy);
        let (fast, slow, done) =
            (self.b.create_block(), self.b.create_block(), self.b.create_block());
        self.b.ins().brif(both, fast, &[], slow, &[]);
        self.b.switch_to_block(fast);
        let (nx, ny) = (self.small(x), self.small(y));
        let cmp = |cc| Some(cc);
        let cc = match op {
            Op2::Lt => cmp(IntCC::SignedLessThan),
            Op2::Le => cmp(IntCC::SignedLessThanOrEqual),
            Op2::Gt => cmp(IntCC::SignedGreaterThan),
            Op2::Ge => cmp(IntCC::SignedGreaterThanOrEqual),
            _ => None,
        };
        match cc {
            Some(cc) => {
                let c = self.b.ins().icmp(cc, nx, ny);
                let w = self.bool_word(c);
                self.set(dst, w);
                self.b.ins().jump(done, &[]);
            }
            None => {
                let n = if op == Op2::Add {
                    self.b.ins().iadd(nx, ny)
                } else {
                    self.b.ins().isub(nx, ny)
                };
                // It fits a payload if extending its low 56 bits gives it back.
                let back = self.small(n);
                let fits = self.b.ins().icmp(IntCC::Equal, back, n);
                let store = self.b.create_block();
                self.b.ins().brif(fits, store, &[], slow, &[]);
                self.b.switch_to_block(store);
                let payload = self.b.ins().band_imm_u(n, ((1u64 << 56) - 1) as i64);
                let w = self.b.ins().bor_imm_u(payload, (crate::word::Tag::Int as i64) << 56);
                self.set(dst, w);
                self.b.ins().jump(done, &[]);
            }
        }
        self.b.switch_to_block(slow);
        self.fallible(H::Op2, &[op as i64, i64::from(dst), i64::from(a), i64::from(b), at]);
        self.b.ins().jump(done, &[]);
        self.b.switch_to_block(done);
    }
}

/// The helpers, in the order of [`H`]: each one's symbol, address, and the number of `i64`
/// parameters after the context.
#[derive(Clone, Copy)]
#[repr(usize)]
enum H {
    Fresh,
    GetSlot,
    HasSlot,
    PutSlot,
    LoadField,
    StoreField,
    CopyField,
    Push,
    Ret,
    Emit,
    Split,
    Unsplit,
    Fail,
    IterStart,
    IterRange,
    IterNext,
    Cached,
    Cache,
    BuildStart,
    BuildPush,
    BuildFinish,
    Op1,
    Op2,
    Op3,
    Field,
    SetField,
    Payload,
    CallFn,
    RetFn,
    StackMark,
    StackReset,
}

type Helper = (&'static str, *const u8, usize);

const HELPERS: &[Helper] = &[
    ("spock_fresh", h_fresh as *const u8, 0),
    ("spock_get_slot", h_get_slot as *const u8, 5),
    ("spock_has_slot", h_has_slot as *const u8, 4),
    ("spock_put_slot", h_put_slot as *const u8, 3),
    ("spock_load_field", h_load_field as *const u8, 3),
    ("spock_store_field", h_store_field as *const u8, 2),
    ("spock_copy_field", h_copy_field as *const u8, 1),
    ("spock_push", h_push as *const u8, 1),
    ("spock_ret", h_ret as *const u8, 0),
    ("spock_emit", h_emit as *const u8, 3),
    ("spock_split", h_split as *const u8, 2),
    ("spock_unsplit", h_unsplit as *const u8, 0),
    ("spock_fail", h_fail as *const u8, 2),
    ("spock_iter_start", h_iter_start as *const u8, 2),
    ("spock_iter_range", h_iter_range as *const u8, 4),
    ("spock_iter_next", h_iter_next as *const u8, 2),
    ("spock_cached", h_cached as *const u8, 2),
    ("spock_cache", h_cache as *const u8, 4),
    ("spock_build_start", h_build_start as *const u8, 1),
    ("spock_build_push", h_build_push as *const u8, 2),
    ("spock_build_finish", h_build_finish as *const u8, 4),
    ("spock_op1", h_op1 as *const u8, 4),
    ("spock_op2", h_op2 as *const u8, 5),
    ("spock_op3", h_op3 as *const u8, 6),
    ("spock_field", h_field as *const u8, 3),
    ("spock_set_field", h_set_field as *const u8, 4),
    ("spock_payload", h_payload as *const u8, 3),
    ("spock_call_fn", h_call_fn as *const u8, 5),
    ("spock_ret_fn", h_ret_fn as *const u8, 1),
    ("spock_stack_mark", h_stack_mark as *const u8, 1),
    ("spock_stack_reset", h_stack_reset as *const u8, 1),
];

/// A run's state, as a helper sees it.
struct Run<'a> {
    ctx: &'a mut Ctx,
    vm: &'a mut Vm<'static, 'static>,
    heap: &'a mut Heap<'static>,
}

impl Run<'_> {
    fn cur(&self) -> &'static [Word] {
        // SAFETY: the run's current state outlives it, and nothing writes it meanwhile.
        unsafe { std::slice::from_raw_parts(self.ctx.cur, self.ctx.cur_len) }
    }

    fn reg(&self, r: i64) -> Word {
        self.vm.regs[r as usize]
    }

    fn set(&mut self, r: i64, w: Word) {
        self.vm.regs[r as usize] = w;
    }

    /// Fails the run with `e`, at instruction `at`.
    fn fail(&mut self, e: Error, at: i64) -> i64 {
        self.ctx.error = Some(e.at(self.vm.code.spans[at as usize]));
        FAILED
    }

    fn tri(&mut self, r: Result<Word>, dst: i64, at: i64) -> i64 {
        match r {
            Ok(w) => {
                self.set(dst, w);
                0
            }
            Err(e) => self.fail(e, at),
        }
    }
}

/// Runs `f` on the run of `ctx`, catching a panic for the run to raise again.
fn helper(ctx: *mut Ctx, f: impl FnOnce(&mut Run) -> i64) -> i64 {
    // SAFETY: machine code passes the context of the run it is in, which lives until the
    // run returns, and the VM, heap and sink it points to are the run's.
    let ctx = unsafe { &mut *ctx };
    let result = catch_unwind(AssertUnwindSafe(|| {
        // SAFETY: as above; the lifetimes are erased only while the run lasts.
        let vm = unsafe { &mut *ctx.vm.cast::<Vm<'static, 'static>>() };
        let heap = unsafe { &mut *ctx.heap.cast::<Heap<'static>>() };
        f(&mut Run { ctx: &mut *ctx, vm, heap })
    }));
    match result {
        Ok(r) => r,
        Err(panic) => {
            ctx.panic = Some(panic);
            PANICKED
        }
    }
}

fn src_of(src: i64) -> Src {
    if src == Src::Cur as i64 { Src::Cur } else { Src::Next }
}

extern "C" fn h_fresh(ctx: *mut Ctx) -> i64 {
    helper(ctx, |r| {
        r.vm.next_overflow.clear();
        0
    })
}

extern "C" fn h_get_slot(ctx: *mut Ctx, dst: i64, src: i64, field: i64, key: i64, at: i64) -> i64 {
    helper(ctx, |r| {
        let key = r.reg(key);
        let cur = r.cur();
        let w = r.vm.get_slot(r.heap, cur, src_of(src), field as u32, key);
        r.tri(w, dst, at)
    })
}

extern "C" fn h_has_slot(ctx: *mut Ctx, dst: i64, src: i64, field: i64, key: i64) -> i64 {
    helper(ctx, |r| {
        let key = r.reg(key);
        let cur = r.cur();
        let has = r.vm.has_slot(r.heap, cur, src_of(src), field as u32, key);
        r.set(dst, Word::bool(has));
        0
    })
}

extern "C" fn h_put_slot(ctx: *mut Ctx, field: i64, key: i64, src: i64) -> i64 {
    helper(ctx, |r| {
        let (key, v) = (r.reg(key), r.reg(src));
        r.vm.put_slot(r.heap, field as u32, key, v);
        0
    })
}

extern "C" fn h_load_field(ctx: *mut Ctx, dst: i64, src: i64, field: i64) -> i64 {
    helper(ctx, |r| {
        let cur = r.cur();
        let w = r.vm.load_field(r.heap, cur, src_of(src), field as u32);
        r.set(dst, w);
        0
    })
}

extern "C" fn h_store_field(ctx: *mut Ctx, field: i64, src: i64) -> i64 {
    helper(ctx, |r| {
        let map = r.reg(src);
        r.vm.store_field(r.heap, field as u32, map);
        0
    })
}

extern "C" fn h_copy_field(ctx: *mut Ctx, field: i64) -> i64 {
    helper(ctx, |r| {
        let (slots, _) = r.vm.map_field(field as u32);
        let cur = r.cur();
        r.vm.next[slots.clone()].copy_from_slice(&cur[slots]);
        r.vm.next_overflow.set(field as u32, None);
        0
    })
}

extern "C" fn h_push(ctx: *mut Ctx, ret: i64) -> i64 {
    helper(ctx, |r| {
        r.vm.stack.push(ret as u32);
        0
    })
}

/// The number to return to, or -1 when the run returns.
extern "C" fn h_ret(ctx: *mut Ctx) -> i64 {
    helper(ctx, |r| {
        if r.vm.stack.len() == r.ctx.base {
            return -1;
        }
        i64::from(r.vm.stack.pop().expect("a return address"))
    })
}

/// 0 to go on, `STOPPED` if the sink or the split stopped the run.
extern "C" fn h_emit(ctx: *mut Ctx, mask: i64, site: i64, at: i64) -> i64 {
    helper(ctx, |r| {
        let mut pos = 0;
        if let Some(split) = &mut r.vm.split {
            match split.emit() {
                Ok(p) => pos = p,
                Err(Enter::Skip) => return 0,
                Err(_) => return STOPPED,
            }
        }
        let cur = r.cur();
        for &v in &r.vm.code.masks[mask as usize] {
            r.vm.next[v as usize] = cur[v as usize];
        }
        let overflow = r.vm.next_overflow.fields();
        let emitted = Emitted { site: site as u32, pos, overflow };
        // SAFETY: the run's sink, which lives until it returns.
        let emit = unsafe { &mut *r.ctx.emit.cast::<Sink<'static, 'static>>() };
        match emit(r.heap, &r.vm.next, emitted) {
            Ok(true) => 0,
            Ok(false) => STOPPED,
            Err(e) => r.fail(e, at),
        }
    })
}

/// 0 to run the iteration, 1 to skip it, 2 to stop.
extern "C" fn h_split(ctx: *mut Ctx, it: i64, nested: i64) -> i64 {
    helper(ctx, |r| {
        let n = r.vm.iters[it as usize].n;
        match &mut r.vm.split {
            Some(split) => match split.enter(n, nested != 0) {
                Enter::Run => 0,
                Enter::Skip => 1,
                Enter::Stop => 2,
            },
            None => 0,
        }
    })
}

extern "C" fn h_unsplit(ctx: *mut Ctx) -> i64 {
    helper(ctx, |r| {
        if let Some(split) = &mut r.vm.split {
            split.leave();
        }
        0
    })
}

extern "C" fn h_fail(ctx: *mut Ctx, message: i64, at: i64) -> i64 {
    helper(ctx, |r| {
        let message = r.vm.code.messages[message as usize].clone();
        r.fail(Error::new(message), at)
    })
}

extern "C" fn h_iter_start(ctx: *mut Ctx, it: i64, src: i64) -> i64 {
    helper(ctx, |r| {
        r.vm.epochs[it as usize] += 1;
        let words = r.heap.store.words(r.reg(src));
        r.vm.iters[it as usize] = Iter { n: words.len(), source: Source::Slice(words), pos: 0 };
        0
    })
}

extern "C" fn h_iter_range(ctx: *mut Ctx, it: i64, lo: i64, hi: i64, at: i64) -> i64 {
    helper(ctx, |r| {
        r.vm.epochs[it as usize] += 1;
        let (lo, hi) = (r.reg(lo), r.reg(hi));
        let iter = match (lo.as_small(), hi.as_small()) {
            (Some(l), Some(h)) => {
                let n = if h < l { 0 } else { (h - l + 1) as usize };
                Iter { source: Source::Range(l), n, pos: 0 }
            }
            _ => match r.heap.range(lo, hi) {
                Ok(set) => {
                    let words = r.heap.store.words(set);
                    Iter { n: words.len(), source: Source::Slice(words), pos: 0 }
                }
                Err(e) => return r.fail(e, at),
            },
        };
        r.vm.iters[it as usize] = iter;
        0
    })
}

/// 0 with the next element in `dst`, 1 when there is none.
extern "C" fn h_iter_next(ctx: *mut Ctx, it: i64, dst: i64) -> i64 {
    helper(ctx, |r| match r.vm.iters[it as usize].next() {
        Some(w) => {
            r.set(dst, w);
            0
        }
        None => 1,
    })
}

extern "C" fn h_cached(ctx: *mut Ctx, epoch: i64, it: i64) -> i64 {
    helper(ctx, |r| i64::from(r.reg(epoch) == Word::from_bits(r.vm.epochs[it as usize])))
}

extern "C" fn h_cache(ctx: *mut Ctx, dst: i64, src: i64, epoch: i64, it: i64) -> i64 {
    helper(ctx, |r| {
        let v = r.reg(src);
        r.set(dst, v);
        let e = Word::from_bits(r.vm.epochs[it as usize]);
        r.set(epoch, e);
        0
    })
}

extern "C" fn h_build_start(ctx: *mut Ctx, b: i64) -> i64 {
    helper(ctx, |r| {
        r.vm.builders[b as usize].clear();
        0
    })
}

extern "C" fn h_build_push(ctx: *mut Ctx, b: i64, src: i64) -> i64 {
    helper(ctx, |r| {
        let w = r.reg(src);
        r.vm.builders[b as usize].push(w);
        0
    })
}

const BUILDS: [Build; 6] =
    [Build::Set, Build::Seq, Build::Map, Build::SortedMap, Build::Tuple, Build::Data];

extern "C" fn h_build_finish(ctx: *mut Ctx, b: i64, dst: i64, kind: i64, at: i64) -> i64 {
    helper(ctx, |r| {
        let w = build(r.heap, BUILDS[kind as usize], &mut r.vm.builders[b as usize]);
        r.tri(w, dst, at)
    })
}

const OP1S: [Op1; 12] = [
    Op1::Not,
    Op1::Neg,
    Op1::Len,
    Op1::Keys,
    Op1::Head,
    Op1::Tail,
    Op1::Elements,
    Op1::UnionAll,
    Op1::Subsets,
    Op1::Min,
    Op1::Max,
    Op1::CtorOf,
];

extern "C" fn h_op1(ctx: *mut Ctx, op: i64, dst: i64, a: i64, at: i64) -> i64 {
    helper(ctx, |r| {
        let w = op1(r.heap, OP1S[op as usize], r.reg(a));
        r.tri(w, dst, at)
    })
}

const OP2S: [Op2; 26] = [
    Op2::Eq,
    Op2::Ne,
    Op2::Lt,
    Op2::Le,
    Op2::Gt,
    Op2::Ge,
    Op2::Add,
    Op2::Sub,
    Op2::Mul,
    Op2::Div,
    Op2::Rem,
    Op2::Union,
    Op2::Intersect,
    Op2::Diff,
    Op2::In,
    Op2::Subset,
    Op2::Concat,
    Op2::Get,
    Op2::HasKey,
    Op2::Remove,
    Op2::Index,
    Op2::Push,
    Op2::Range,
    Op2::Maps,
    Op2::With,
    Op2::Without,
];

extern "C" fn h_op2(ctx: *mut Ctx, op: i64, dst: i64, a: i64, b: i64, at: i64) -> i64 {
    helper(ctx, |r| {
        let w = op2(r.heap, OP2S[op as usize], r.reg(a), r.reg(b));
        r.tri(w, dst, at)
    })
}

const OP3S: [Op3; 3] = [Op3::Put, Op3::SetIndex, Op3::Slice];

extern "C" fn h_op3(ctx: *mut Ctx, op: i64, dst: i64, a: i64, b: i64, c: i64, at: i64) -> i64 {
    helper(ctx, |r| {
        let (a, b, c) = (r.reg(a), r.reg(b), r.reg(c));
        let w = match OP3S[op as usize] {
            Op3::Put => Ok(r.heap.put(a, b, c)),
            Op3::SetIndex => r.heap.set_index(a, b, c),
            Op3::Slice => r.heap.slice(a, b, c),
        };
        r.tri(w, dst, at)
    })
}

extern "C" fn h_field(ctx: *mut Ctx, dst: i64, src: i64, index: i64) -> i64 {
    helper(ctx, |r| {
        let w = r.heap.field(r.reg(src), index as u32);
        r.set(dst, w);
        0
    })
}

extern "C" fn h_set_field(ctx: *mut Ctx, dst: i64, src: i64, index: i64, value: i64) -> i64 {
    helper(ctx, |r| {
        let (t, v) = (r.reg(src), r.reg(value));
        let w = r.heap.set_field(t, index as u32, v);
        r.set(dst, w);
        0
    })
}

extern "C" fn h_payload(ctx: *mut Ctx, dst: i64, src: i64, index: i64) -> i64 {
    helper(ctx, |r| {
        let w = r.heap.payload(r.reg(src), index as u32);
        r.set(dst, w);
        0
    })
}

/// Saves the caller's frame and sets the parameters; machine code then jumps to the body.
/// The frame returns to the dispatch number `ret`.
extern "C" fn h_call_fn(ctx: *mut Ctx, func: i64, args: i64, dst: i64, ret: i64, at: i64) -> i64 {
    helper(ctx, |r| {
        if r.vm.frames.len() >= MAX_DEPTH {
            let e = Error::new(format!("a recursion deeper than {MAX_DEPTH} calls"));
            return r.fail(e, at);
        }
        let vm = &mut *r.vm;
        let code = vm.code;
        let f = &code.functions[func as usize];
        vm.args.clear();
        for i in 0..f.params.len() {
            vm.args.push(vm.regs[code.args[args as usize + i] as usize]);
        }
        let (rg, it, bd) = (f.regs, f.iters, f.builders);
        let frame = Frame {
            func: func as u32,
            ret: ret as usize,
            dst: dst as Reg,
            regs: vm.regs[rg.0 as usize..rg.1 as usize].to_vec(),
            iters: (it.0..it.1)
                .map(|i| std::mem::replace(&mut vm.iters[i as usize], Iter::empty()))
                .collect(),
            builders: (bd.0..bd.1).map(|b| std::mem::take(&mut vm.builders[b as usize])).collect(),
        };
        vm.frames.push(frame);
        for (p, v) in f.params.iter().zip(&vm.args) {
            vm.regs[*p as usize] = *v;
        }
        0
    })
}

/// Restores the caller's frame, sets the result, and returns the dispatch number to go to.
extern "C" fn h_ret_fn(ctx: *mut Ctx, src: i64) -> i64 {
    helper(ctx, |r| {
        let vm = &mut *r.vm;
        let v = vm.regs[src as usize];
        let frame = vm.frames.pop().expect("a frame");
        let f = &vm.code.functions[frame.func as usize];
        let (rg, it, bd) = (f.regs, f.iters, f.builders);
        vm.regs[rg.0 as usize..rg.1 as usize].copy_from_slice(&frame.regs);
        for (k, iter) in (it.0..it.1).zip(frame.iters) {
            vm.iters[k as usize] = iter;
        }
        for (k, builder) in (bd.0..bd.1).zip(frame.builders) {
            vm.builders[k as usize] = builder;
        }
        vm.regs[frame.dst as usize] = v;
        frame.ret as i64
    })
}

extern "C" fn h_stack_mark(ctx: *mut Ctx, dst: i64) -> i64 {
    helper(ctx, |r| {
        let w = Word::int(r.vm.stack.len() as i32);
        r.set(dst, w);
        0
    })
}

extern "C" fn h_stack_reset(ctx: *mut Ctx, src: i64) -> i64 {
    helper(ctx, |r| {
        let depth = r.reg(src).as_small().expect("a stack depth");
        r.vm.stack.truncate(depth as usize);
        0
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_op_tables_are_in_declaration_order() {
        assert!(OP1S.iter().enumerate().all(|(i, op)| *op as usize == i));
        assert!(OP2S.iter().enumerate().all(|(i, op)| *op as usize == i));
        assert!(OP3S.iter().enumerate().all(|(i, op)| *op as usize == i));
        assert!(BUILDS.iter().enumerate().all(|(i, b)| *b as usize == i));
        assert_eq!(HELPERS.len(), H::StackReset as usize + 1);
    }
}
