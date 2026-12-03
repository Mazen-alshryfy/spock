//! GPU-accelerated bit-packed exact-state model checking for Spock (RFD0010).
//!
//! Lowers typed `spock_ir::Program` into a fixed-width bit-packed state machine (`PackedProgram`)
//! with 100% exact states (zero lossy fingerprints), verifies semantics via a packed CPU oracle,
//! and JIT-compiles directly to Apple Silicon Metal Shading Language (MSL 3.2) compute kernels.

pub mod eval;
pub mod layout;
pub mod lower;
pub mod msl;

#[cfg(target_os = "macos")]
pub mod metal_rt;

use std::time::Instant;

use spock_engine::{Options, Outcome, Report, Seed};
use spock_ir::Program;

use crate::{
    eval::{PackedOutcome, run_packed_cpu},
    layout::{Ineligible, PackError},
    lower::lower,
};

#[cfg(target_os = "macos")]
pub use crate::metal_rt::GpuStats;

#[cfg(not(target_os = "macos"))]
#[derive(Clone, Debug, Default)]
pub struct GpuStats {
    pub compile_ms: f64,
    pub bfs_ms: f64,
    pub expand_ms: f64,
    pub claim_ms: f64,
    pub commit_ms: f64,
    pub rehash_ms: f64,
    pub grow_ms: f64,
    pub levels: u32,
    pub rehashes: u32,
    pub table_cap: usize,
    pub slab_cap: usize,
    pub state_words: usize,
    pub flat_actions: usize,
}

/// Which execution backend to use for `PackedProgram`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Backend {
    /// Native Metal GPU (falls back to `Err` if unavailable).
    Metal,
    /// Bit-packed CPU reference oracle (1:1 semantic verifier).
    PackedCpu,
}

/// Result of attempting a GPU/packed check.
#[derive(Debug)]
#[allow(clippy::large_enum_variant)]
pub enum GpuCheckResult {
    /// Completed on the packed/GPU backend (or replayed via `spock_engine` on violation).
    Checked { report: Report, stats: GpuStats, int_bits: u32, replayed_on_cpu: bool },
    /// Model is outside the GPU-eligible subset; caller should fall back to `spock_engine::run`.
    Ineligible(Ineligible),
}

/// Extra GPU-specific options beyond `spock_engine::Options`.
#[derive(Clone, Copy, Debug, Default)]
pub struct GpuOptions {
    /// If true, check safety invariants, step properties, constraints, and deadlock on GPU
    /// even when the model also declares temporal liveness properties.
    pub skip_liveness: bool,
}

/// Runs model checking on `program` using the selected packed/GPU backend.
///
/// Automatically seeds initial states via `spock_engine::seed` (guaranteeing 100% TLC parity on
/// constants, assumptions, and initial-state checks), auto-widens signed `Int` fields across
/// `8 -> 16 -> 32` bits if needed, and replays on `spock_engine::run` if a violation or runtime
/// evaluation error occurs so the returned `Report` carries the exact shortest trace.
pub fn check(
    program: &Program,
    options: &Options,
    backend: Backend,
) -> Result<GpuCheckResult, String> {
    check_with_options(program, options, GpuOptions::default(), backend)
}

/// Same as [`check`], with explicit [`GpuOptions`].
pub fn check_with_options(
    program: &Program,
    options: &Options,
    gpu_options: GpuOptions,
    backend: Backend,
) -> Result<GpuCheckResult, String> {
    let t_total = Instant::now();
    let seed = spock_engine::seed(program, options);
    let (consts, init_states, init_generated) = match seed {
        Seed::Done(report) => {
            return Ok(GpuCheckResult::Checked {
                report,
                stats: GpuStats::default(),
                int_bits: 0,
                replayed_on_cpu: false,
            });
        }
        Seed::Ready { consts, init_states, init_generated } => {
            (consts, init_states, init_generated)
        }
    };

    const INT_WIDTHS_SIGNED: &[u32] = &[6, 8, 16, 32];
    const INT_WIDTHS_U3: &[u32] = &[3, 6, 8, 16, 32];
    let int_widths = if lower::program_prefers_unsigned3(program, &init_states) {
        INT_WIDTHS_U3
    } else {
        INT_WIDTHS_SIGNED
    };
    const SEQ_CAPS: [u32; 4] = [3, 7, 15, 31];
    let mut int_idx = 0usize;
    let mut seq_idx = 0usize;

    loop {
        let int_bits = int_widths[int_idx];
        let seq_cap = SEQ_CAPS[seq_idx];
        let prog = match lower(
            program,
            &consts,
            &init_states,
            int_bits,
            seq_cap,
            gpu_options.skip_liveness,
        ) {
            Ok(p) => p,
            Err(inel) => return Ok(GpuCheckResult::Ineligible(inel)),
        };

        let mut init_packed = Vec::with_capacity(init_states.len());
        let mut widen_int = false;
        let mut widen_seq = false;
        for st in &init_states {
            match prog.layout.pack_state(st) {
                Ok(words) => init_packed.push(words),
                Err(PackError::IntOverflow { .. }) => {
                    widen_int = true;
                    break;
                }
                Err(PackError::SeqOverflow { .. }) => {
                    widen_seq = true;
                    break;
                }
                Err(PackError::RangeViolation { .. }) => {
                    let report = spock_engine::check(program, options);
                    return Ok(GpuCheckResult::Checked {
                        report,
                        stats: GpuStats::default(),
                        int_bits,
                        replayed_on_cpu: true,
                    });
                }
                Err(PackError::Unsupported(msg)) => {
                    return Ok(GpuCheckResult::Ineligible(Ineligible::new(msg)));
                }
            }
        }
        if widen_int {
            if int_idx + 1 < int_widths.len() {
                int_idx += 1;
                continue;
            }
            return Ok(GpuCheckResult::Ineligible(Ineligible::new(
                "unbounded Int field exceeded 32-bit GPU slot width",
            )));
        }
        if widen_seq {
            if seq_idx + 1 < SEQ_CAPS.len() {
                seq_idx += 1;
                continue;
            }
            return Ok(GpuCheckResult::Ineligible(Ineligible::new(
                "Seq<T> exceeded maximum GPU capacity 31",
            )));
        }

        let (outcome, stats) = match backend {
            Backend::PackedCpu => {
                let t = Instant::now();
                let out = run_packed_cpu(&prog, &init_packed, init_generated, options.max_distinct);
                let st = GpuStats {
                    bfs_ms: t.elapsed().as_secs_f64() * 1000.0,
                    state_words: prog.layout.words,
                    flat_actions: prog.actions.len(),
                    ..GpuStats::default()
                };
                (out, st)
            }
            Backend::Metal => {
                #[cfg(target_os = "macos")]
                {
                    match metal_rt::run_metal(
                        &prog,
                        &init_packed,
                        init_generated,
                        options.max_distinct,
                    ) {
                        Ok(res) => res,
                        Err(reason) => {
                            return Ok(GpuCheckResult::Ineligible(Ineligible::new(format!(
                                "Metal backend fell back to CPU: {reason}"
                            ))));
                        }
                    }
                }
                #[cfg(not(target_os = "macos"))]
                {
                    return Ok(GpuCheckResult::Ineligible(Ineligible::new(
                        "Metal backend is only available on macOS",
                    )));
                }
            }
        };

        match outcome {
            PackedOutcome::IntOverflow => {
                if int_idx + 1 < int_widths.len() {
                    int_idx += 1;
                    continue;
                }
                return Ok(GpuCheckResult::Ineligible(Ineligible::new(
                    "unbounded Int field exceeded 32-bit GPU slot width",
                )));
            }
            PackedOutcome::SeqOverflow => {
                if seq_idx + 1 < SEQ_CAPS.len() {
                    seq_idx += 1;
                    continue;
                }
                return Ok(GpuCheckResult::Ineligible(Ineligible::new(
                    "Seq<T> exceeded maximum GPU capacity 31",
                )));
            }
            PackedOutcome::SetDomainExceeded => {
                return Ok(GpuCheckResult::Ineligible(Ineligible::new(
                    "runtime set element exceeded finite GPU bitset domain",
                )));
            }
            PackedOutcome::Ok { distinct, generated, depth } => {
                let report = Report {
                    outcome: Outcome::Ok,
                    distinct,
                    generated,
                    depth,
                    elapsed: t_total.elapsed(),
                    unchecked: Vec::new(),
                };
                return Ok(GpuCheckResult::Checked {
                    report,
                    stats,
                    int_bits,
                    replayed_on_cpu: false,
                });
            }
            PackedOutcome::MaxDistinctExceeded { distinct, generated, depth } => {
                let max = options.max_distinct.unwrap_or(distinct);
                let report = Report {
                    outcome: Outcome::Error {
                        message: format!("stopped after {distinct} distinct states (limit {max})"),
                        span: None,
                        trace: Vec::new(),
                    },
                    distinct,
                    generated,
                    depth,
                    elapsed: t_total.elapsed(),
                    unchecked: Vec::new(),
                };
                return Ok(GpuCheckResult::Checked {
                    report,
                    stats,
                    int_bits,
                    replayed_on_cpu: false,
                });
            }
            PackedOutcome::InvariantViolated { .. }
            | PackedOutcome::StepPropertyViolated { .. }
            | PackedOutcome::Deadlock { .. }
            | PackedOutcome::EvalError => {
                // Violation or runtime eval error: replay via Cranelift CPU for exact trace.
                let report = spock_engine::check(program, options);
                return Ok(GpuCheckResult::Checked {
                    report,
                    stats,
                    int_bits,
                    replayed_on_cpu: true,
                });
            }
        }
    }
}
