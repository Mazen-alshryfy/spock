// Times what every `spock check --gpu` pays before its first kernel: Metal device creation, the
// command queue, a first buffer, and a first (cached) library compile.
fn main() {
    let t = std::time::Instant::now();
    let d = metal::Device::system_default().expect("no Metal device");
    let t_dev = t.elapsed();
    let q = d.new_command_queue();
    let t_q = t.elapsed();
    let b = d.new_buffer(1 << 20, metal::MTLResourceOptions::StorageModeShared);
    let t_b = t.elapsed();
    let src = "kernel void k(device uint* a [[buffer(0)]], uint i [[thread_position_in_grid]]) { a[i] = i; }";
    let lib = d.new_library_with_source(src, &metal::CompileOptions::new()).expect("compile");
    let f = lib.get_function("k", None).expect("fn");
    let _p = d.new_compute_pipeline_state_with_function(&f).expect("pipeline");
    let t_l = t.elapsed();
    println!("device {:.1} ms, +queue {:.1} ms, +buffer {:.1} ms, +cached library and pipeline {:.1} ms (len {})",
        t_dev.as_secs_f64() * 1e3, (t_q - t_dev).as_secs_f64() * 1e3, (t_b - t_q).as_secs_f64() * 1e3,
        (t_l - t_b).as_secs_f64() * 1e3, b.length() + q.label().len() as u64);
}
