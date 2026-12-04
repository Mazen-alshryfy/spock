use super::*;
use ArithMode::{Checked, Saturating, Wrapping};
use BitVecError::{DivisionByZero, Overflow, ShiftOutOfBounds};
use Signedness::{Signed, Unsigned};

// The oracle uses Rust's corresponding native-width primitives, not widened arithmetic
// and masking as in the kernel. Check exact bits as well as mathematical denotation.
macro_rules! differential {
    ($width:ident, $sign:ident, $native:ty, $raw:ty, $cases:expr) => {{
        let ty = BitVecType { signedness: $sign, width: IntWidth::$width };
        let bits = |value: $native| (value as $raw) as u64;
        let value = |n| BitVec::from_bits(ty, bits(n)).unwrap();
        // Track both type and bits in the comparison, including when a result is zero.
        let result = |r: Result<BitVec, BitVecError>| r.map(|v| (v.ty(), v.bits()));
        let expected = |r: Result<$native, BitVecError>| r.map(|n| (ty, bits(n)));
        let cases = $cases;
        for &a in &cases {
            let lhs = value(a);
            assert_eq!(lhs.to_int(), a as i128);
            assert_eq!(BitVec::from_int(ty, a as i128), Ok(lhs));
            assert_eq!(result(Ok(lhs.bit_not())), expected(Ok(!a)));
            for &b in &cases {
                let rhs = value(b);
                let check = |op, mode, want| {
                    assert_eq!(
                        result(lhs.arith(op, mode, rhs)),
                        expected(want),
                        "{ty}: {a} {op:?} {b} ({mode:?})"
                    );
                };
                check(ArithOp::Add, Checked, a.checked_add(b).ok_or(Overflow));
                check(ArithOp::Sub, Checked, a.checked_sub(b).ok_or(Overflow));
                check(ArithOp::Mul, Checked, a.checked_mul(b).ok_or(Overflow));
                check(ArithOp::Add, Wrapping, Ok(a.wrapping_add(b)));
                check(ArithOp::Sub, Wrapping, Ok(a.wrapping_sub(b)));
                check(ArithOp::Mul, Wrapping, Ok(a.wrapping_mul(b)));
                check(ArithOp::Add, Saturating, Ok(a.saturating_add(b)));
                check(ArithOp::Sub, Saturating, Ok(a.saturating_sub(b)));
                check(ArithOp::Mul, Saturating, Ok(a.saturating_mul(b)));

                let div_err = if b == 0 { DivisionByZero } else { Overflow };
                assert_eq!(
                    result(lhs.div_rem(DivRemOp::Div, rhs)),
                    expected(a.checked_div(b).ok_or(div_err))
                );
                assert_eq!(
                    result(lhs.div_rem(DivRemOp::Rem, rhs)),
                    expected(a.checked_rem(b).ok_or(div_err))
                );
                assert_eq!(lhs.compare(rhs), Ok(a.cmp(&b)));
                assert_eq!(lhs.cmp(&rhs), a.cmp(&b));
                assert_eq!(result(lhs.bitwise(BitOp::And, rhs)), expected(Ok(a & b)));
                assert_eq!(result(lhs.bitwise(BitOp::Or, rhs)), expected(Ok(a | b)));
                assert_eq!(result(lhs.bitwise(BitOp::Xor, rhs)), expected(Ok(a ^ b)));

                let shift_err = ShiftOutOfBounds { count: b as i128, width: ty.width };
                let checked_count = u32::try_from(b as i128).ok();
                assert_eq!(
                    result(lhs.bitwise(BitOp::Shl, rhs)),
                    expected(checked_count.and_then(|k| a.checked_shl(k)).ok_or(shift_err))
                );
                assert_eq!(
                    result(lhs.bitwise(BitOp::Shr, rhs)),
                    expected(checked_count.and_then(|k| a.checked_shr(k)).ok_or(shift_err))
                );
                // Rust's native wrapping shifts take a u32; truncating to that keeps
                // the low 3..6 bits, which suffice for all four power-of-two widths.
                assert_eq!(
                    result(lhs.bitwise(BitOp::WrappingShl, rhs)),
                    expected(Ok(a.wrapping_shl(b as u32)))
                );
                assert_eq!(
                    result(lhs.bitwise(BitOp::WrappingShr, rhs)),
                    expected(Ok(a.wrapping_shr(b as u32)))
                );
            }
        }
    }};
}

#[test]
fn exhaustive_i8() {
    differential!(W8, Signed, i8, u8, (i8::MIN..=i8::MAX).collect::<Vec<_>>());
}

#[test]
fn exhaustive_u8() {
    differential!(W8, Unsigned, u8, u8, (u8::MIN..=u8::MAX).collect::<Vec<_>>());
}

/// Edge values include both sides of the sign boundary, and shift counts around the width.
/// Add a reproducible spread of other bit patterns for each of the larger widths.
fn sample_bits(width: u32) -> Vec<u64> {
    let mask = u64::MAX >> (64 - width);
    let sign = 1_u64 << (width - 1);
    let w = u64::from(width);
    let mut cases = vec![
        0,
        1,
        2,
        3,
        w - 1,
        w,
        w + 1,
        2 * w,
        sign - 1,
        sign,
        sign + 1,
        mask - w,
        mask - 2,
        mask - 1,
        mask,
    ];
    // Exercise counts that would incorrectly become valid if narrowed to u32 first.
    if width == 64 {
        cases.extend([1 << 32, (1 << 32) + 1, (1 << 32) + w - 1]);
    }
    let mut state = 0xbc8e_6f07_2149_aa43_u64;
    for _ in 0..64 {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        cases.push(state & mask);
    }
    cases
}

// `differential!` takes an iterable slice/array/Vec of native operands.
macro_rules! sample {
    ($native:ty) => {
        sample_bits(<$native>::BITS).into_iter().map(|raw| raw as $native).collect::<Vec<_>>()
    };
}

#[test]
fn differential_wider_types() {
    differential!(W16, Signed, i16, u16, sample!(i16));
    differential!(W16, Unsigned, u16, u16, sample!(u16));
    differential!(W32, Signed, i32, u32, sample!(i32));
    differential!(W32, Unsigned, u32, u32, sample!(u32));
    differential!(W64, Signed, i64, u64, sample!(i64));
    differential!(W64, Unsigned, u64, u64, sample!(u64));
}

#[test]
fn checked_boundaries_and_total_type_order() {
    use IntWidth::*;
    let types = [Unsigned, Signed]
        .into_iter()
        .flat_map(|signedness| [W8, W16, W32, W64].map(|width| BitVecType { signedness, width }));
    let mut ordered = Vec::new();
    for ty in types {
        let (min, max) = ty.bounds();
        let low = BitVec::from_int(ty, min).unwrap();
        let high = BitVec::from_int(ty, max).unwrap();
        assert_eq!(low.to_int(), min);
        assert_eq!(high.to_int(), max);
        assert_eq!(BitVec::from_bits(ty, low.bits()), Ok(low));
        assert_eq!(BitVec::from_bits(ty, high.bits()), Ok(high));
        for value in [min - 1, max + 1, i128::MIN, i128::MAX] {
            assert_eq!(BitVec::from_int(ty, value), Err(BitVecError::IntOutOfRange { ty, value }));
        }
        if let Some(bits) = ty.width.mask().checked_add(1) {
            assert_eq!(BitVec::from_bits(ty, bits), Err(BitVecError::BitsOutOfRange { ty, bits }));
        }
        ordered.extend([low, high]);
    }
    let mut reversed = ordered.clone();
    reversed.reverse();
    reversed.sort_unstable();
    assert_eq!(reversed, ordered);

    let u64_max =
        BitVec::from_bits(BitVecType { signedness: Unsigned, width: W64 }, u64::MAX).unwrap();
    assert_eq!(u64_max.to_int(), 18_446_744_073_709_551_615);
    assert_eq!(u64_max.bits(), u64::MAX);
}

#[test]
fn all_binary_families_reject_mixed_types() {
    let left = BitVecType { signedness: Signed, width: IntWidth::W8 };
    let a = BitVec::from_bits(left, 1).unwrap();
    for right in
        [BitVecType { signedness: Unsigned, ..left }, BitVecType { width: IntWidth::W16, ..left }]
    {
        let b = BitVec::from_bits(right, 0).unwrap();
        let err = BitVecError::TypeMismatch { left, right };
        assert_eq!(a.arith(ArithOp::Add, Checked, b), Err(err));
        assert_eq!(a.arith(ArithOp::Sub, Wrapping, b), Err(err));
        assert_eq!(a.arith(ArithOp::Mul, Saturating, b), Err(err));
        assert_eq!(a.div_rem(DivRemOp::Div, b), Err(err));
        assert_eq!(a.bitwise(BitOp::And, b), Err(err));
        assert_eq!(a.bitwise(BitOp::Shl, b), Err(err));
        assert_eq!(a.compare(b), Err(err));
        assert_ne!(BitVec::from_bits(right, 1).unwrap(), a);
    }
}
