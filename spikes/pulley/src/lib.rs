//! Spike: Cranelift makes Pulley bytecode that calls Rust helpers, and Pulley runs it, the
//! same way natively and in wasm32-unknown-unknown.
//!
//! The function is `demo(ctx, n) -> sum`: a loop of `n` iterations that reads a word from host
//! memory each time and, when `ctx[2]` says so, calls a host function on each iteration, which
//! counts its calls in `ctx[1]`.

use std::ptr::NonNull;

use cranelift_codegen::{
    Context,
    control::ControlPlane,
    ir::{
        AbiParam, ExtFuncData, ExternalName, InstBuilder, MemFlagsData, Signature,
        UserExternalName, UserFuncName, condcodes::IntCC, types::I64,
    },
    isa::{self, CallConv, TargetIsa},
    settings::{self, Configurable},
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use pulley_interpreter::{
    XReg,
    interp::{DoneReason, RegType, Val, Vm, XRegVal},
};

/// A host function Pulley code may call: the context and one argument, as `i64`s.
type Host = fn(*mut u64, i64) -> i64;

/// Counts its calls in `ctx[1]`, and returns its argument plus one.
fn host_add(ctx: *mut u64, v: i64) -> i64 {
    // SAFETY: the caller passes the context the run was given, of at least 3 words.
    unsafe { *ctx.add(1) += 1 };
    v + 1
}

const HOSTS: [Host; 1] = [host_add];

/// Pulley code, with each host call's id patched in.
pub struct Code {
    bytes: Vec<u8>,
}

fn isa() -> Result<std::sync::Arc<dyn TargetIsa>, String> {
    // Pulley code works on the host's pointers, so its pointer width is the host's.
    let name = if cfg!(target_pointer_width = "64") { "pulley64" } else { "pulley32" };
    let mut flags = settings::builder();
    flags.set("opt_level", "speed").map_err(|e| e.to_string())?;
    isa::lookup_by_name(name)
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(flags))
        .map_err(|e| e.to_string())
}

/// Compiles `demo` to Pulley bytecode.
pub fn compile() -> Result<Code, String> {
    let isa = isa()?;
    let ptr = isa.pointer_type();
    let call_conv = CallConv::triple_default(isa.triple());
    let mut ctx = Context::new();
    let mut sig = Signature::new(call_conv);
    sig.params.push(AbiParam::new(ptr));
    sig.params.push(AbiParam::new(I64));
    sig.returns.push(AbiParam::new(I64));
    ctx.func.signature = sig.clone();
    ctx.func.name = UserFuncName::user(0, 0);

    let mut fctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
    // The host function: not colocated, so Cranelift calls it with `call_indirect_host`.
    let mut host_sig = Signature::new(call_conv);
    host_sig.params.push(AbiParam::new(ptr));
    host_sig.params.push(AbiParam::new(I64));
    host_sig.returns.push(AbiParam::new(I64));
    let host_sig = b.import_signature(host_sig);
    let name = b.func.declare_imported_user_function(UserExternalName::new(1, 0));
    let host = b.import_function(ExtFuncData {
        name: ExternalName::user(name),
        signature: host_sig,
        colocated: false,
        patchable: false,
    });

    let entry = b.create_block();
    let head = b.create_block();
    let body = b.create_block();
    let call = b.create_block();
    let step = b.create_block();
    let done = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.append_block_param(head, I64); // i
    b.append_block_param(head, I64); // sum
    b.append_block_param(step, I64); // sum
    b.switch_to_block(entry);
    let (ctx_v, n) = (b.block_params(entry)[0], b.block_params(entry)[1]);
    let zero = b.ins().iconst(I64, 0);
    b.ins().jump(head, &[zero.into(), zero.into()]);

    b.switch_to_block(head);
    let (i, sum) = (b.block_params(head)[0], b.block_params(head)[1]);
    let more = b.ins().icmp(IntCC::SignedLessThan, i, n);
    b.ins().brif(more, body, &[], done, &[sum.into()]);

    b.switch_to_block(body);
    let flags = MemFlagsData::trusted();
    let x = b.ins().load(I64, flags, ctx_v, 0);
    let sum1 = b.ins().iadd(sum, x);
    let sum1 = b.ins().iadd(sum1, i);
    let calls = b.ins().load(I64, flags, ctx_v, 16);
    b.ins().brif(calls, call, &[], step, &[sum1.into()]);

    b.switch_to_block(call);
    let r = b.ins().call(host, &[ctx_v, sum1]);
    let r = b.inst_results(r)[0];
    b.ins().jump(step, &[r.into()]);

    b.switch_to_block(step);
    let sum2 = b.block_params(step)[0];
    let i1 = b.ins().iadd_imm_s(i, 1);
    b.ins().jump(head, &[i1.into(), sum2.into()]);

    b.switch_to_block(done);
    b.append_block_param(done, I64);
    let result = b.block_params(done)[0];
    b.ins().return_(&[result]);
    b.seal_all_blocks();
    b.finalize(isa.frontend_config());

    let compiled = ctx.compile(&*isa, &mut ControlPlane::default()).map_err(|e| format!("{e:?}"))?;
    let mut bytes = compiled.code_buffer().to_vec();
    let at = host_id_offset();
    for reloc in compiled.buffer.relocs() {
        match reloc.kind {
            cranelift_codegen::binemit::Reloc::PulleyCallIndirectHost => {
                // The one host function is id 0.
                bytes[reloc.offset as usize + at] = 0;
            }
            other => return Err(format!("an unexpected relocation {other:?}")),
        }
    }
    Ok(Code { bytes })
}

/// Where `call_indirect_host`'s id byte is in its encoding.
fn host_id_offset() -> usize {
    let mut probe = Vec::new();
    pulley_interpreter::encode::call_indirect_host(&mut probe, 0xab_u8);
    probe.iter().position(|b| *b == 0xab).expect("the id byte")
}

impl Code {
    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    /// Runs `demo(ctx, n)` on `vm`, calling the host as the code asks.
    pub fn run(&self, vm: &mut Vm, ctx: &mut [u64; 3], n: i64) -> Result<i64, String> {
        let func = NonNull::new(self.bytes.as_ptr().cast_mut()).expect("code");
        // SAFETY: `func` is the start of the function compiled with this signature, and `ctx`
        // outlives the run.
        unsafe {
            let lr = vm.call_start(&[XRegVal::new_ptr(ctx.as_mut_ptr()).into(), Val::from(n)]);
            let mut pc = func;
            loop {
                match vm.call_run(pc) {
                    DoneReason::ReturnToHost(()) => break,
                    DoneReason::CallIndirectHost { id, resume } => {
                        let state = vm.state_mut();
                        let (a, v) = (state[XReg::x0].get_ptr::<u64>(), state[XReg::x1].get_i64());
                        let r = HOSTS[id as usize](a, v);
                        state[XReg::x0].set_i64(r);
                        pc = resume;
                    }
                    DoneReason::Trap { .. } => return Err("a trap".into()),
                }
            }
            let mut rets = vm.call_end(lr, [RegType::XReg]);
            match rets.next() {
                Some(Val::XReg(x)) => Ok(x.get_i64()),
                _ => Err("no result".into()),
            }
        }
    }
}

/// What the function computes, in Rust.
pub fn expected(x: u64, n: i64, calls: bool) -> i64 {
    let mut sum = 0i64;
    for i in 0..n {
        sum = sum.wrapping_add(x as i64).wrapping_add(i);
        if calls {
            sum += 1;
        }
    }
    sum
}

/// The wasm entry: compiles the code and runs it, returning what it computed minus what it
/// should have, so 0 is success, and the host calls made in the high bits are left out.
#[cfg(target_arch = "wasm32")]
mod wasm {
    #[unsafe(no_mangle)]
    pub extern "C" fn spike_compile_len() -> i64 {
        match super::compile() {
            Ok(code) => code.len() as i64,
            Err(_) => -1,
        }
    }

    /// Runs the loop `n` times, with a host call each iteration if `calls`. Returns the error,
    /// 0 when the result is right.
    #[unsafe(no_mangle)]
    pub extern "C" fn spike_run(n: i64, calls: i32) -> i64 {
        let Ok(code) = super::compile() else { return -1 };
        let Ok(mut vm) = pulley_interpreter::interp::Vm::new() else { return -2 };
        let mut ctx = [3u64, 0, calls as u64];
        match code.run(&mut vm, &mut ctx, n) {
            Ok(sum) => {
                let calls_ok = ctx[1] == if calls != 0 { n as u64 } else { 0 };
                if !calls_ok {
                    return -3;
                }
                sum - super::expected(3, n, calls != 0)
            }
            Err(_) => -4,
        }
    }
}
