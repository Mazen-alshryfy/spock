//! Fixed-width integer semantics shared by the front end and execution backends.
//!
//! Mirrors `TypedTLA/{Syntax,Eval,Order,BitVec}.lean`. This module defines the numeric
//! kernel and the typed operations a backend receives after lowering.

use std::cmp::Ordering;
use std::fmt;

mod codec;
mod ir;
pub use codec::ParseBitVecError;
pub use ir::BvOp;

use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IntWidth {
    W8,
    W16,
    W32,
    W64,
}

impl IntWidth {
    pub const fn bits(self) -> u32 {
        match self {
            Self::W8 => 8,
            Self::W16 => 16,
            Self::W32 => 32,
            Self::W64 => 64,
        }
    }

    pub const fn mask(self) -> u64 {
        u64::MAX >> (64 - self.bits())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Signedness {
    Unsigned,
    Signed,
}

/// Derived order is the Lean `bvTag` order: unsigned widths first, then signed widths.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BitVecType {
    pub signedness: Signedness,
    pub width: IntWidth,
}

impl BitVecType {
    /// Inclusive bounds on the mathematical integer denoted by a value of this type.
    pub const fn bounds(self) -> (i128, i128) {
        match self.signedness {
            Signedness::Unsigned => (0, self.width.mask() as i128),
            Signedness::Signed => {
                let half = 1_i128 << (self.width.bits() - 1);
                (-half, half - 1)
            }
        }
    }
}

impl fmt::Display for BitVecType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let prefix = match self.signedness {
            Signedness::Unsigned => 'u',
            Signedness::Signed => 'i',
        };
        write!(f, "{prefix}{}", self.width.bits())
    }
}

#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ArithMode {
    Checked,
    Wrapping,
    Saturating,
}

#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ArithOp {
    Add,
    Sub,
    Mul,
}

#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DivRemOp {
    Div,
    Rem,
}

#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BitOp {
    And,
    Or,
    Xor,
    Shl,
    Shr,
    WrappingShl,
    WrappingShr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BitVecError {
    BitsOutOfRange { ty: BitVecType, bits: u64 },
    IntOutOfRange { ty: BitVecType, value: i128 },
    TypeMismatch { left: BitVecType, right: BitVecType },
    Overflow,
    DivisionByZero,
    ShiftOutOfBounds { count: i128, width: IntWidth },
}

impl fmt::Display for BitVecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::BitsOutOfRange { ty, bits } => write!(f, "bits {bits:#x} do not fit in {ty}"),
            Self::IntOutOfRange { ty, value } => write!(f, "integer {value} does not fit in {ty}"),
            Self::TypeMismatch { left, right } => write!(f, "expected {left}, found {right}"),
            Self::Overflow => f.write_str("fixed-width integer overflow"),
            Self::DivisionByZero => f.write_str("division by zero"),
            Self::ShiftOutOfBounds { count, width } => {
                write!(f, "shift count {count} is outside 0..{}", width.bits())
            }
        }
    }
}

impl std::error::Error for BitVecError {}

/// A type and its exact two's-complement bit pattern, with no bits set above the width.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BitVec {
    ty: BitVecType,
    bits: u64,
}

impl BitVec {
    /// Validate raw bits at a representation boundary; never silently truncate them.
    pub fn from_bits(ty: BitVecType, bits: u64) -> Result<Self, BitVecError> {
        if bits > ty.width.mask() {
            return Err(BitVecError::BitsOutOfRange { ty, bits });
        }
        Ok(Self { ty, bits })
    }

    /// Construct from an exact mathematical integer, e.g. for a literal or a checked cast.
    pub fn from_int(ty: BitVecType, value: i128) -> Result<Self, BitVecError> {
        let (min, max) = ty.bounds();
        if !(min..=max).contains(&value) {
            return Err(BitVecError::IntOutOfRange { ty, value });
        }
        Ok(Self::low_bits(ty, value as u64))
    }

    fn low_bits(ty: BitVecType, bits: u64) -> Self {
        Self { ty, bits: bits & ty.width.mask() }
    }

    pub const fn ty(self) -> BitVecType {
        self.ty
    }

    pub const fn bits(self) -> u64 {
        self.bits
    }

    pub const fn to_int(self) -> i128 {
        let bits = self.bits as i128;
        let width = self.ty.width.bits();
        match self.ty.signedness {
            Signedness::Signed if bits >= 1_i128 << (width - 1) => bits - (1_i128 << width),
            _ => bits,
        }
    }

    fn require_same_type(self, rhs: Self) -> Result<(), BitVecError> {
        if self.ty != rhs.ty {
            return Err(BitVecError::TypeMismatch { left: self.ty, right: rhs.ty });
        }
        Ok(())
    }

    pub fn arith(self, op: ArithOp, mode: ArithMode, rhs: Self) -> Result<Self, BitVecError> {
        self.require_same_type(rhs)?;
        if mode == ArithMode::Wrapping {
            let bits = match op {
                ArithOp::Add => self.bits.wrapping_add(rhs.bits),
                ArithOp::Sub => self.bits.wrapping_sub(rhs.bits),
                ArithOp::Mul => self.bits.wrapping_mul(rhs.bits),
            };
            return Ok(Self::low_bits(self.ty, bits));
        }

        // Only an unsigned 64-bit product can exceed i128. Compute it exactly in u128
        // and apply the width's bound before narrowing.
        if op == ArithOp::Mul && self.ty.signedness == Signedness::Unsigned {
            let product = u128::from(self.bits) * u128::from(rhs.bits);
            let max = u128::from(self.ty.width.mask());
            if product > max && mode == ArithMode::Checked {
                return Err(BitVecError::Overflow);
            }
            return Ok(Self::low_bits(self.ty, product.min(max) as u64));
        }

        let (a, b) = (self.to_int(), rhs.to_int());
        let result = match op {
            ArithOp::Add => a + b,
            ArithOp::Sub => a - b,
            ArithOp::Mul => a * b,
        };
        if mode == ArithMode::Saturating {
            let (min, max) = self.ty.bounds();
            return Ok(Self::low_bits(self.ty, result.clamp(min, max) as u64));
        }
        Self::from_int(self.ty, result).map_err(|_| BitVecError::Overflow)
    }

    /// Truncates toward zero. Both operators error if the quotient is unrepresentable
    /// (signed `MIN / -1`), even though the remainder itself would fit.
    pub fn div_rem(self, op: DivRemOp, rhs: Self) -> Result<Self, BitVecError> {
        self.require_same_type(rhs)?;
        let (a, b) = (self.to_int(), rhs.to_int());
        if b == 0 {
            return Err(BitVecError::DivisionByZero);
        }
        let quotient = Self::from_int(self.ty, a / b).map_err(|_| BitVecError::Overflow)?;
        Ok(match op {
            DivRemOp::Div => quotient,
            DivRemOp::Rem => Self::low_bits(self.ty, (a % b) as u64),
        })
    }

    /// Checked shifts only check the count, not discarded bits. Wrapping shifts reduce
    /// the raw count modulo width. Right shifts extend the sign only for signed types.
    pub fn bitwise(self, op: BitOp, rhs: Self) -> Result<Self, BitVecError> {
        self.require_same_type(rhs)?;
        let bits = match op {
            BitOp::And => self.bits & rhs.bits,
            BitOp::Or => self.bits | rhs.bits,
            BitOp::Xor => self.bits ^ rhs.bits,
            BitOp::Shl | BitOp::Shr | BitOp::WrappingShl | BitOp::WrappingShr => {
                let width = self.ty.width;
                let count = rhs.bits;
                let shift = match op {
                    BitOp::WrappingShl | BitOp::WrappingShr => count % u64::from(width.bits()),
                    // As in `shift_guard_iff_nonneg_lt_width`, a signed negative count's
                    // raw bits are already >= width, so this guard covers both cases.
                    _ if count < u64::from(width.bits()) => count,
                    _ => return Err(BitVecError::ShiftOutOfBounds { count: rhs.to_int(), width }),
                };
                match (op, self.ty.signedness) {
                    (BitOp::Shl | BitOp::WrappingShl, _) => self.bits << shift,
                    (_, Signedness::Unsigned) => self.bits >> shift,
                    (_, Signedness::Signed) => (self.to_int() >> shift) as u64,
                }
            }
        };
        Ok(Self::low_bits(self.ty, bits))
    }

    pub fn bit_not(self) -> Self {
        Self::low_bits(self.ty, !self.bits)
    }

    /// Numeric comparison for the language's ordering operators; unlike canonical
    /// [`Ord`], it rejects operands with different types.
    pub fn compare(self, rhs: Self) -> Result<Ordering, BitVecError> {
        self.require_same_type(rhs)?;
        Ok(self.to_int().cmp(&rhs.to_int()))
    }
}

impl Ord for BitVec {
    fn cmp(&self, rhs: &Self) -> Ordering {
        self.ty.cmp(&rhs.ty).then_with(|| self.to_int().cmp(&rhs.to_int()))
    }
}

impl PartialOrd for BitVec {
    fn partial_cmp(&self, rhs: &Self) -> Option<Ordering> {
        Some(self.cmp(rhs))
    }
}

#[cfg(test)]
mod tests;
