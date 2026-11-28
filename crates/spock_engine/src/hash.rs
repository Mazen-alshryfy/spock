//! Hashing words. A folded 64x64->128 multiply per 8 bytes, as wyhash does: two
//! instructions on AArch64 (`mul`, `umulh`), and good enough spread for linear probing.

const K0: u64 = 0xa076_1d64_78bd_642f;
const K1: u64 = 0xe703_7ed1_a0b4_28db;

#[inline(always)]
fn fold(a: u64, b: u64) -> u64 {
    let m = u128::from(a) * u128::from(b);
    (m as u64) ^ ((m >> 64) as u64)
}

/// The hash of `words`.
#[inline]
pub fn words(words: &[u32]) -> u64 {
    let mut h = K0 ^ words.len() as u64;
    let (pairs, rest) = words.as_chunks::<2>();
    for [lo, hi] in pairs {
        let v = u64::from(*lo) | (u64::from(*hi) << 32);
        h = fold(h ^ v, K1);
    }
    if let [last] = rest {
        h = fold(h ^ u64::from(*last), K1);
    }
    fold(h, K0 ^ K1)
}
