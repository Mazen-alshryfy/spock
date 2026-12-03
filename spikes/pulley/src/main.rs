//! Runs the spike natively: compile time, code size, correctness, and loop speed on Pulley
//! against the same loop in Rust.

use std::time::Instant;

fn main() {
    let t = Instant::now();
    let code = pulley_spike::compile().expect("compiles");
    println!("compile: {:?}, {} bytes of Pulley code", t.elapsed(), code.len());
    let mut vm = pulley_interpreter::interp::Vm::new().expect("a vm");
    let n = 10_000_000;
    for calls in [false, true] {
        let mut ctx = [3u64, 0, calls as u64];
        let t = Instant::now();
        let sum = code.run(&mut vm, &mut ctx, n).expect("runs");
        let elapsed = t.elapsed();
        assert_eq!(sum, pulley_spike::expected(3, n, calls));
        assert_eq!(ctx[1], if calls { n as u64 } else { 0 });
        println!(
            "pulley, host call each iteration: {calls}: {elapsed:?} for {n} iterations, {:.1} ns each",
            elapsed.as_nanos() as f64 / n as f64
        );
    }
    let t = Instant::now();
    let sum = std::hint::black_box(pulley_spike::expected(std::hint::black_box(3), n, false));
    println!("rust: {:?} ({sum})", t.elapsed());
}
