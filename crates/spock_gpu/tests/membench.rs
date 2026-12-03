//! Memory-system microbenchmarks for the Metal GPU this machine has (RFD0010).
//!
//! The exact-state BFS kernels are bound by how fast the GPU reads and writes memory, so the
//! table and frontier designs follow these numbers: random reads against a table of a given
//! size (which shows the cache the GPU reaches before DRAM), how many loads one thread keeps in
//! flight, what a compare-and-swap and a shared counter cost, and the sequential ceiling.
//!
//! Run through the shared GPU slot:
//! `/tmp/axo-gpu/gpu-run "<who>" cargo gc test --release -p spock_gpu --test membench -- --ignored --nocapture`
//! `MEMBENCH=<substring>` runs only the kernels whose name contains it.

#![cfg(target_os = "macos")]

use std::time::Instant;

use metal::{
    Buffer, ComputePipelineState, Device, MTLCommandBufferStatus, MTLResourceOptions, MTLSize,
};

const MSL: &str = r#"
#include <metal_stdlib>
using namespace metal;

struct P { uint mask; uint k; uint cmask; uint span; };

inline uint mix(uint x) {
    x ^= x >> 16u; x *= 0x7feb352du; x ^= x >> 15u; x *= 0x846ca68bu; x ^= x >> 16u;
    return x;
}

// The hashing alone: what the loops below cost with no memory access.
kernel void alu_only(device const uint* tbl [[buffer(0)]], device uint* out [[buffer(1)]],
                     constant P& p [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    uint acc = 0u;
    uint x = mix(gid ^ 0x9e3779b9u);
    for (uint i = 0u; i < p.k; ++i) { x = mix(x + 0x9e3779b9u); acc += x & p.mask; }
    out[gid] = acc;
}

// One independent random read per iteration.
kernel void rand_read1(device const uint* tbl [[buffer(0)]], device uint* out [[buffer(1)]],
                       constant P& p [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    uint acc = 0u;
    uint x = mix(gid ^ 0x9e3779b9u);
    for (uint i = 0u; i < p.k; ++i) { x = mix(x + 0x9e3779b9u); acc += tbl[x & p.mask]; }
    out[gid] = acc;
}

// Four independent random reads issued before any is used.
kernel void rand_read4(device const uint* tbl [[buffer(0)]], device uint* out [[buffer(1)]],
                       constant P& p [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    uint acc = 0u;
    uint x = mix(gid ^ 0x9e3779b9u);
    for (uint i = 0u; i < p.k; i += 4u) {
        uint a = mix(x + 0x9e3779b9u); uint b = mix(a + 0x9e3779b9u);
        uint c = mix(b + 0x9e3779b9u); uint d = mix(c + 0x9e3779b9u);
        x = d;
        uint va = tbl[a & p.mask]; uint vb = tbl[b & p.mask];
        uint vc = tbl[c & p.mask]; uint vd = tbl[d & p.mask];
        acc += va + vb + vc + vd;
    }
    out[gid] = acc;
}

// Sixteen independent random reads issued before any is used.
kernel void rand_read16(device const uint* tbl [[buffer(0)]], device uint* out [[buffer(1)]],
                        constant P& p [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    uint acc = 0u;
    uint x = mix(gid ^ 0x9e3779b9u);
    for (uint i = 0u; i < p.k; i += 16u) {
        uint idx[16];
        for (uint j = 0u; j < 16u; ++j) { x = mix(x + 0x9e3779b9u); idx[j] = x & p.mask; }
        uint v[16];
        for (uint j = 0u; j < 16u; ++j) { v[j] = tbl[idx[j]]; }
        for (uint j = 0u; j < 16u; ++j) { acc += v[j]; }
    }
    out[gid] = acc;
}

// Each read's address depends on the previous read: no two loads of a thread overlap.
kernel void chase(device const uint* tbl [[buffer(0)]], device uint* out [[buffer(1)]],
                  constant P& p [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    uint x = mix(gid ^ 0x9e3779b9u);
    for (uint i = 0u; i < p.k; ++i) { x = mix(tbl[x & p.mask] + x + 0x9e3779b9u); }
    out[gid] = x;
}

// Two reads per iteration, the second in the same 64-byte line as the first.
kernel void rand_read_pair_line(device const uint* tbl [[buffer(0)]], device uint* out [[buffer(1)]],
                                constant P& p [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    uint acc = 0u;
    uint x = mix(gid ^ 0x9e3779b9u);
    for (uint i = 0u; i < p.k; ++i) {
        x = mix(x + 0x9e3779b9u);
        uint s = x & p.mask;
        acc += tbl[s] + tbl[s ^ 1u];
    }
    out[gid] = acc;
}

// A random read, then `span` words read in order from there (a state verified out of a slab).
kernel void rand_read_span(device const uint* tbl [[buffer(0)]], device uint* out [[buffer(1)]],
                           constant P& p [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    uint acc = 0u;
    uint x = mix(gid ^ 0x9e3779b9u);
    for (uint i = 0u; i < p.k; ++i) {
        x = mix(x + 0x9e3779b9u);
        uint s = x & p.mask;
        for (uint j = 0u; j < p.span; ++j) acc += tbl[(s + j) & p.mask];
    }
    out[gid] = acc;
}

kernel void rand_atomic_load(device atomic_uint* tbl [[buffer(0)]], device uint* out [[buffer(1)]],
                             constant P& p [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    uint acc = 0u;
    uint x = mix(gid ^ 0x9e3779b9u);
    for (uint i = 0u; i < p.k; ++i) {
        x = mix(x + 0x9e3779b9u);
        acc += atomic_load_explicit(&tbl[x & p.mask], memory_order_relaxed);
    }
    out[gid] = acc;
}

kernel void rand_cas(device atomic_uint* tbl [[buffer(0)]], device uint* out [[buffer(1)]],
                     constant P& p [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    uint acc = 0u;
    uint x = mix(gid ^ 0x9e3779b9u);
    for (uint i = 0u; i < p.k; ++i) {
        x = mix(x + 0x9e3779b9u);
        uint expected = 0u;
        atomic_compare_exchange_weak_explicit(&tbl[x & p.mask], &expected, x | 1u,
            memory_order_relaxed, memory_order_relaxed);
        acc += expected;
    }
    out[gid] = acc;
}

kernel void rand_write(device uint* tbl [[buffer(0)]], device uint* out [[buffer(1)]],
                       constant P& p [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    uint x = mix(gid ^ 0x9e3779b9u);
    for (uint i = 0u; i < p.k; ++i) { x = mix(x + 0x9e3779b9u); tbl[x & p.mask] = x; }
    out[gid] = x;
}

// Each thread reads its own run of `k` consecutive words.
kernel void seq_read(device const uint* tbl [[buffer(0)]], device uint* out [[buffer(1)]],
                     constant P& p [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    uint acc = 0u;
    uint base = gid * p.k;
    for (uint i = 0u; i < p.k; ++i) { acc += tbl[(base + i) & p.mask]; }
    out[gid] = acc;
}

kernel void seq_write(device uint* tbl [[buffer(0)]], device uint* out [[buffer(1)]],
                      constant P& p [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    uint base = gid * p.k;
    for (uint i = 0u; i < p.k; ++i) { tbl[(base + i) & p.mask] = base + i; }
    out[gid] = base;
}

// Appends through shared counters: one fetch-add per item on one of `cmask + 1` counters, then
// a write at the reserved position of that counter's run (a radix partition's scatter).
kernel void partition_append(device uint* tbl [[buffer(0)]], device atomic_uint* ctr [[buffer(1)]],
                             constant P& p [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    uint x = mix(gid ^ 0x9e3779b9u);
    uint shift = 32u - popcount(p.cmask);
    uint run = (p.mask + 1u) / (p.cmask + 1u);
    for (uint i = 0u; i < p.k; ++i) {
        x = mix(x + 0x9e3779b9u);
        uint b = (p.cmask == 0u) ? 0u : (x >> shift);
        uint pos = atomic_fetch_add_explicit(&ctr[b * 16u], 1u, memory_order_relaxed);
        tbl[b * run + (pos & (run - 1u))] = x;
    }
}

// Only the fetch-adds of the kernel above.
kernel void counters(device uint* tbl [[buffer(0)]], device atomic_uint* ctr [[buffer(1)]],
                     constant P& p [[buffer(2)]], uint gid [[thread_position_in_grid]]) {
    uint x = mix(gid ^ 0x9e3779b9u);
    uint shift = 32u - popcount(p.cmask);
    for (uint i = 0u; i < p.k; ++i) {
        x = mix(x + 0x9e3779b9u);
        uint b = (p.cmask == 0u) ? 0u : (x >> shift);
        atomic_fetch_add_explicit(&ctr[b * 16u], 1u, memory_order_relaxed);
    }
}

// Partitioned CAS on a 2 GiB table (512 partitions x 4 MiB each):
// Threadgroups are ordered by partition `b = tg_id / tgs_per_part`, so hardware linear TG dispatch
// naturally keeps only 1-2 partitions (4-8 MiB) active in the 24 MiB SLC at any instant!
kernel void part_cas_ordered(
    device atomic_uint* tbl [[buffer(0)]],
    device uint* out [[buffer(1)]],
    constant P& p [[buffer(2)]],
    uint tg_id [[threadgroup_position_in_grid]],
    uint tid [[thread_position_in_threadgroup]],
    uint tgs [[threads_per_threadgroup]])
{
    // p.span = tgs_per_part, p.mask = part_mask (e.g. (1<<20)-1), p.k = ops per thread
    uint b = tg_id / p.span;
    uint local_tg = tg_id - b * p.span;
    uint part_base = b * (p.mask + 1u);
    uint gid = tg_id * tgs + tid;
    uint acc = 0u;
    uint x = mix(gid ^ 0x9e3779b9u ^ (local_tg * 131u));
    for (uint i = 0u; i < p.k; ++i) {
        x = mix(x + 0x9e3779b9u);
        uint slot = part_base + (x & p.mask);
        uint expected = 0u;
        atomic_compare_exchange_weak_explicit(&tbl[slot], &expected, x | 1u,
            memory_order_relaxed, memory_order_relaxed);
        acc += expected;
    }
    out[gid] = acc;
}

// Multi-word partitioned scatter (2 words = 8B for QUOT32/INLINE62, 12 words = 48B for SLAB).
kernel void scatter_span(
    device uint* out_buf [[buffer(0)]],
    device atomic_uint* ctr [[buffer(1)]],
    constant P& p [[buffer(2)]],
    uint gid [[thread_position_in_grid]])
{
    // p.cmask = P - 1, p.span = words per item, p.mask = slice_cap (power of 2) - 1
    uint x = mix(gid ^ 0x9e3779b9u);
    uint shift = 32u - popcount(p.cmask);
    size_t slice = size_t(p.mask + 1u);
    for (uint i = 0u; i < p.k; ++i) {
        x = mix(x + 0x9e3779b9u);
        uint b = x >> shift;
        uint pos = atomic_fetch_add_explicit(&ctr[b * 16u], 1u, memory_order_relaxed) & p.mask;
        size_t base = (size_t(b) * slice + size_t(pos)) * size_t(p.span);
        for (uint w = 0u; w < p.span; ++w) {
            out_buf[base + w] = x + w;
        }
    }
}
"#;

#[repr(C)]
#[derive(Clone, Copy)]
struct Params {
    mask: u32,
    k: u32,
    cmask: u32,
    span: u32,
}

struct Gpu {
    device: Device,
    queue: metal::CommandQueue,
    lib: metal::Library,
}

impl Gpu {
    fn pipe(&self, name: &str) -> ComputePipelineState {
        let f = self.lib.get_function(name, None).unwrap_or_else(|e| panic!("kernel {name}: {e}"));
        self.device
            .new_compute_pipeline_state_with_function(&f)
            .unwrap_or_else(|e| panic!("pipeline {name}: {e}"))
    }

    fn buffer(&self, bytes: usize) -> Buffer {
        let buf = self.device.new_buffer(bytes as u64, MTLResourceOptions::StorageModeShared);
        assert!(!buf.contents().is_null(), "allocating {bytes} bytes");
        buf
    }

    /// Runs `pipe` over `threads` threads and returns the wall seconds of the fastest of
    /// `reps` runs.
    fn time(
        &self,
        pipe: &ComputePipelineState,
        threads: usize,
        buffers: [&Buffer; 2],
        params: Params,
        reps: usize,
    ) -> f64 {
        let pbuf = self.buffer(std::mem::size_of::<Params>());
        // SAFETY: `pbuf` is a freshly allocated `StorageModeShared` buffer of `size_of::<Params>()` bytes.
        unsafe { *pbuf.contents().cast::<Params>() = params };
        let mut best = f64::INFINITY;
        for _ in 0..reps {
            let cmd = self.queue.new_command_buffer();
            let enc = cmd.new_compute_command_encoder();
            enc.set_compute_pipeline_state(pipe);
            enc.set_buffer(0, Some(buffers[0]), 0);
            enc.set_buffer(1, Some(buffers[1]), 0);
            enc.set_buffer(2, Some(&pbuf), 0);
            let tg = (pipe.max_total_threads_per_threadgroup() as usize).min(256);
            enc.dispatch_threads(MTLSize::new(threads as u64, 1, 1), MTLSize::new(tg as u64, 1, 1));
            enc.end_encoding();
            let t = Instant::now();
            cmd.commit();
            cmd.wait_until_completed();
            let secs = t.elapsed().as_secs_f64();
            assert_eq!(cmd.status(), MTLCommandBufferStatus::Completed, "command buffer failed");
            best = best.min(secs);
        }
        best
    }
}

fn wanted(name: &str) -> bool {
    std::env::var("MEMBENCH").map_or(true, |f| name.contains(&f))
}

fn human_bytes(bytes: usize) -> String {
    if bytes >= 1 << 30 {
        format!("{:.0} GiB", bytes as f64 / (1u64 << 30) as f64)
    } else if bytes >= 1 << 20 {
        format!("{:.0} MiB", bytes as f64 / (1u64 << 20) as f64)
    } else {
        format!("{:.0} KiB", bytes as f64 / 1024.0)
    }
}

#[test]
#[ignore]
fn gpu_membench() {
    let device = Device::system_default().expect("a Metal device");
    let queue = device.new_command_queue();
    let lib = device
        .new_library_with_source(MSL, &metal::CompileOptions::new())
        .unwrap_or_else(|e| panic!("membench MSL: {e}"));
    let gpu = Gpu { device, queue, lib };
    eprintln!(
        "device: {} | recommended working set {:.1} GiB",
        gpu.device.name(),
        gpu.device.recommended_max_working_set_size() as f64 / (1u64 << 30) as f64
    );

    let threads: usize = 1 << 21;
    let k: u32 = 64;
    let ops = threads as f64 * f64::from(k);
    let out = gpu.buffer(threads * 4);
    let max_words: usize = 1 << 30; // 4 GiB
    let table = gpu.buffer(max_words * 4);
    // SAFETY: `table` has `max_words * 4` bytes in `StorageModeShared` and no GPU work is in flight.
    unsafe { std::ptr::write_bytes(table.contents().cast::<u8>(), 0, max_words * 4) };

    // Table sizes from 256 KiB to 4 GiB.
    let sizes: Vec<u32> = (16..=30).step_by(2).collect();

    eprintln!("\n== random access: million operations per second, by table size ==");
    eprint!("{:<22}", "kernel");
    for &bits in &sizes {
        eprint!("{:>9}", human_bytes((1usize << bits) * 4));
    }
    eprintln!();
    for name in [
        "alu_only",
        "rand_read1",
        "rand_read4",
        "rand_read16",
        "chase",
        "rand_read_pair_line",
        "rand_atomic_load",
        "rand_cas",
        "rand_write",
    ] {
        if !wanted(name) {
            continue;
        }
        let pipe = gpu.pipe(name);
        eprint!("{name:<22}");
        for &bits in &sizes {
            let params = Params { mask: (1u32 << bits) - 1, k, cmask: 0, span: 0 };
            if name == "rand_cas" {
                // An empty table each time, so every compare-and-swap is the one that stores.
                // SAFETY: `(1 << bits) * 4 <= max_words * 4` and `table` is idle.
                unsafe {
                    std::ptr::write_bytes(table.contents().cast::<u8>(), 0, (1usize << bits) * 4)
                };
            }
            let reps = if name == "rand_cas" { 1 } else { 2 };
            let secs = gpu.time(&pipe, threads, [&table, &out], params, reps);
            eprint!("{:>9.0}", ops / secs / 1e6);
        }
        eprintln!();
    }

    if wanted("rand_read_span") {
        eprintln!(
            "\n== a random read then `span` words in order (4 GiB table): million spans per second =="
        );
        let pipe = gpu.pipe("rand_read_span");
        for span in [1u32, 2, 4, 8, 12, 16, 32] {
            let params = Params { mask: (max_words - 1) as u32, k, cmask: 0, span };
            let secs = gpu.time(&pipe, threads, [&table, &out], params, 2);
            eprintln!(
                "span {span:>2} words: {:>7.0} M spans/s  {:>6.1} GB/s read",
                ops / secs / 1e6,
                ops * f64::from(span) * 4.0 / secs / 1e9
            );
        }
    }

    eprintln!("\n== sequential: GB per second ==");
    for name in ["seq_read", "seq_write"] {
        if !wanted(name) {
            continue;
        }
        let pipe = gpu.pipe(name);
        for run in [16u32, 64, 256, 1024] {
            // The whole 4 GiB, in runs of `run` words per thread.
            let n = max_words / run as usize;
            let params = Params { mask: (max_words - 1) as u32, k: run, cmask: 0, span: 0 };
            let out_big = gpu.buffer(n * 4);
            let secs = gpu.time(&pipe, n, [&table, &out_big], params, 2);
            eprintln!(
                "{name:<10} run {run:>4} words/thread: {:>6.1} GB/s",
                (max_words * 4) as f64 / secs / 1e9
            );
        }
    }

    eprintln!("\n== shared counters and partitioned appends: million operations per second ==");
    let ctr = gpu.buffer((1 << 16) * 64);
    for name in ["counters", "partition_append"] {
        if !wanted(name) {
            continue;
        }
        let pipe = gpu.pipe(name);
        for cbits in [0u32, 4, 8, 10, 12, 16] {
            // SAFETY: `ctr` was allocated with `(1 << 16) * 64` bytes and is idle.
            unsafe { std::ptr::write_bytes(ctr.contents().cast::<u8>(), 0, (1 << 16) * 64) };
            let params =
                Params { mask: (max_words - 1) as u32, k, cmask: (1u32 << cbits) - 1, span: 0 };
            let secs = gpu.time(&pipe, threads, [&table, &ctr], params, 1);
            eprintln!("{name:<18} {:>6} counters: {:>7.0} M/s", 1u32 << cbits, ops / secs / 1e6);
        }
    }

    if wanted("part_cas_ordered") {
        eprintln!(
            "\n== ordered partitioned CAS on 2 GiB table (512 x 4 MiB, ZERO barriers): M ops/s =="
        );
        let pipe = gpu.pipe("part_cas_ordered");
        let part_words: usize = 1 << 20; // 4 MiB per partition
        let num_parts: usize = 512; // 2 GiB total
        let table2g = gpu.buffer(num_parts * part_words * 4);
        for tgs_per_part in [16u32, 32, 64, 128, 256] {
            // SAFETY: `table2g` has `num_parts * part_words * 4` bytes and is idle.
            unsafe {
                std::ptr::write_bytes(
                    table2g.contents().cast::<u8>(),
                    0,
                    num_parts * part_words * 4,
                )
            };
            let total_tgs = num_parts * (tgs_per_part as usize);
            let total_threads = total_tgs * 256;
            let ops_per_thread = ((128 * 1024 * 1024) / total_threads).max(1) as u32;
            let total_ops = total_threads as f64 * f64::from(ops_per_thread);
            let out_p = gpu.buffer(total_threads * 4);
            let params = Params {
                mask: (part_words - 1) as u32,
                k: ops_per_thread,
                cmask: 0,
                span: tgs_per_part,
            };
            let secs = gpu.time(&pipe, total_threads, [&table2g, &out_p], params, 1);
            eprintln!(
                "tgs/part={tgs_per_part:>3} (k={ops_per_thread:>2}, ops={:.0}M): {:>7.0} M CAS/s",
                total_ops / 1e6,
                total_ops / secs / 1e6
            );
        }
    }

    if wanted("scatter_span") {
        eprintln!("\n== multi-word partitioned scatter into 1 GiB buf: M items/s & GB/s ==");
        let pipe = gpu.pipe("scatter_span");
        let buf1g = gpu.buffer(1usize << 30); // 1 GiB = 256M u32 words
        let ctr_s = gpu.buffer(4096 * 64);
        let th: usize = 1 << 20; // 1M threads
        for span in [2u32, 12u32] {
            let kk: u32 = if span == 2 { 32 } else { 8 };
            let items = th as f64 * f64::from(kk);
            let max_items = (1usize << 28) / (span as usize); // words / span
            for pbits in [6u32, 8, 9, 10, 11, 12] {
                let nb = 1usize << pbits;
                let slice = (max_items / nb).next_power_of_two() >> 1;
                if slice < 256 {
                    continue;
                }
                // SAFETY: `ctr_s` has `4096 * 64 >= nb * 64` bytes and is idle.
                unsafe { std::ptr::write_bytes(ctr_s.contents().cast::<u8>(), 0, nb * 64) };
                let params =
                    Params { mask: (slice - 1) as u32, k: kk, cmask: (nb - 1) as u32, span };
                let secs = gpu.time(&pipe, th, [&buf1g, &ctr_s], params, 1);
                eprintln!(
                    "span={span:>2}w ({:>2}B) P={nb:>4}: {:>6.0} M items/s  {:>5.1} GB/s",
                    span * 4,
                    items / secs / 1e6,
                    items * f64::from(span * 4) / secs / 1e9
                );
            }
        }
    }
}
