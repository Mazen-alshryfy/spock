//! Red-team probe: the Metal JIT cost of one MSL file from `gpucheck --dump-msl PREFIX`
//! (PREFIX.<int_bits>.metal), cold. Prints one JSON line per compile: the library (front end)
//! and pipeline (AGX back end) times.
//!
//!   cp redteam/gpu/mslcompile.rs crates/spock_gpu/examples/
//!   cargo gc build --release -p spock_gpu --example mslcompile
//!   mslcompile FILE.metal [--repeats N] [--warm | --front-end-only] [--kernels A,B]
//!
//! The user-wide Metal shader cache is shared with other sessions: never clear it. To compile
//! cold anyway, each repeat changes the program. By default it adds `if (gid == NONCE) return;`
//! at the top of every kernel with a `[[thread_position_in_grid]]` argument, which changes each
//! pipeline's IR, so both caches miss: this is what a first `spock check --gpu` pays. A comment
//! alone (`--front-end-only`, the old behaviour) only defeats the front end's cache; the back
//! end's compiled pipelines still hit, which hid most of e8c8096's JIT regression (P2-AO:
//! bcast_byz four 1.6 s with a comment, 25 s really). `--warm` compiles the source unchanged.
//! `--kernels` builds pipelines for those kernels only (default: every kernel in the library), as
//! spock_gpu does since 3753385, which compiles `expand_and_insert` first and the rest on demand.
use std::time::Instant;

/// `src` with `if (ID == nonce) { return; }` after the opening brace of every kernel, where ID
/// is the kernel's `[[thread_position_in_grid]]` argument or, for per-threadgroup kernels (the
/// partitioned claim and rehash kernels), its `[[threadgroup_position_in_grid]]` argument, so
/// every kernel's IR changes and the back end's per-function cache can't hit; the count of
/// kernels changed. Neither id reaches 2^31, and the nonce has its top bit set, so the branch
/// never runs (and a threadgroup id returns a whole group at once, never one thread before a
/// barrier).
fn ir_nonce(src: &str, nonce: u32) -> (String, usize) {
    fn arg_before(sig: &str, attr: &str) -> Option<String> {
        let at = sig.find(attr)?;
        let head = sig[..at].trim_end();
        let name: String = head.chars().rev().take_while(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
        (!name.is_empty()).then(|| name.chars().rev().collect())
    }
    let mut out = String::with_capacity(src.len() + 256);
    let mut rest = src;
    let mut changed = 0;
    while let Some(k) = rest.find("kernel void ") {
        let Some(open) = rest[k..].find('{').map(|o| k + o) else { break };
        let sig = &rest[k..open];
        out.push_str(&rest[..=open]);
        let id = arg_before(sig, "[[thread_position_in_grid]]")
            .or_else(|| arg_before(sig, "[[threadgroup_position_in_grid]]"));
        if let Some(id) = id {
            out.push_str(&format!("\n    if ({id} == {nonce}u) {{ return; }}"));
            changed += 1;
        }
        rest = &rest[open + 1..];
    }
    out.push_str(rest);
    (out, changed)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let path = args.get(1).expect("usage: mslcompile FILE.metal [--repeats N] [--warm | --front-end-only] [--kernels A,B]");
    let mut repeats = 3usize;
    let (mut warm, mut front_end_only) = (false, false);
    let mut only: Option<Vec<String>> = None;
    let mut i = 2;
    while i < args.len() {
        match args[i].as_str() {
            "--repeats" => { repeats = args[i + 1].parse().unwrap(); i += 1; }
            "--warm" => warm = true,
            "--front-end-only" => front_end_only = true,
            "--kernels" => { only = Some(args[i + 1].split(',').map(str::to_owned).collect()); i += 1; }
            other => panic!("unknown flag {other}"),
        }
        i += 1;
    }
    let src = std::fs::read_to_string(path).unwrap();
    let device = metal::Device::system_default().expect("no Metal device");
    let seed = std::process::id() as u64 * 1_000_000_007
        + std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos() as u64;
    for r in 0..repeats {
        // A thread id that never occurs (grids stay far below 2^31), different every repeat.
        let nonce = 0x8000_0000u32 | ((seed.wrapping_add(r as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 33) as u32);
        let (msl, nonced) = if warm {
            (src.clone(), 0)
        } else if front_end_only {
            (format!("{src}\n// nonce {seed}-{r}\n"), 0)
        } else {
            ir_nonce(&src, nonce)
        };
        let mode = if warm { "warm" } else if front_end_only { "front_end_cold" } else { "cold" };
        let t0 = Instant::now();
        let lib = device.new_library_with_source(&msl, &metal::CompileOptions::new()).expect("compile");
        let lib_ms = t0.elapsed().as_secs_f64() * 1e3;
        let names = match &only {
            Some(k) => k.clone(),
            None => lib.function_names(),
        };
        let t1 = Instant::now();
        for n in &names {
            let f = lib.get_function(n, None).unwrap();
            let _p = device.new_compute_pipeline_state_with_function(&f).expect("pipeline");
        }
        let pso_ms = t1.elapsed().as_secs_f64() * 1e3;
        println!(
            "{{\"file\":\"{path}\",\"mode\":\"{mode}\",\"warm\":{warm},\"repeat\":{r},\"bytes\":{},\"kernels\":{},\"nonced_kernels\":{nonced},\"lib_ms\":{lib_ms:.1},\"pso_ms\":{pso_ms:.1},\"total_ms\":{:.1}}}",
            msl.len(), names.len(), lib_ms + pso_ms
        );
    }
}
