//! Source literals and the exact scalar wire format. A `u64::MAX` value is
//! `18446744073709551615u64` in source and
//! `{"type":"u64","value":"18446744073709551615"}` on the wire.

use std::fmt;
use std::str::FromStr;

use serde::de::{self, MapAccess, Visitor, value::MapAccessDeserializer};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::{BitVec, BitVecType, IntWidth, Signedness};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParseBitVecError {
    UnknownType,
    InvalidDecimal,
    OutOfRange(BitVecType),
}

impl fmt::Display for ParseBitVecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::UnknownType => {
                f.write_str("expected a fixed-width integer type (u8..u64 or i8..i64)")
            }
            Self::InvalidDecimal => f.write_str("invalid fixed-width decimal integer"),
            Self::OutOfRange(ty) => write!(f, "decimal integer does not fit in {ty}"),
        }
    }
}

impl std::error::Error for ParseBitVecError {}

impl FromStr for BitVecType {
    type Err = ParseBitVecError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let (signedness, width) = if let Some(width) = s.strip_prefix('u') {
            (Signedness::Unsigned, width)
        } else if let Some(width) = s.strip_prefix('i') {
            (Signedness::Signed, width)
        } else {
            return Err(ParseBitVecError::UnknownType);
        };
        let width = match width {
            "8" => IntWidth::W8,
            "16" => IntWidth::W16,
            "32" => IntWidth::W32,
            "64" => IntWidth::W64,
            _ => return Err(ParseBitVecError::UnknownType),
        };
        Ok(Self { signedness, width })
    }
}

impl fmt::Display for BitVec {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}{}", self.to_int(), self.ty())
    }
}

impl FromStr for BitVec {
    type Err = ParseBitVecError;

    /// A single suffixed source literal, with an optional leading minus and `_`
    /// separators between digits. Apply the sign before checking the type's bounds.
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let suffix = s.find(['u', 'i']).ok_or(ParseBitVecError::UnknownType)?;
        let (digits, suffix) = s.split_at(suffix);
        parse_decimal(suffix.parse()?, digits, Decimal::Source)
    }
}

#[derive(Clone, Copy)]
enum Decimal {
    Source,
    Wire,
}

fn parse_decimal(ty: BitVecType, s: &str, syntax: Decimal) -> Result<BitVec, ParseBitVecError> {
    use ParseBitVecError::{InvalidDecimal, OutOfRange};
    let (negative, digits) = s.strip_prefix('-').map_or((false, s), |rest| (true, rest));
    if matches!(syntax, Decimal::Wire) && digits.starts_with('0') && (negative || digits != "0") {
        return Err(InvalidDecimal);
    }

    // Every legal magnitude fits in u64, including i64::MIN's and u64::MAX's.
    // Keep checking syntax if the magnitude overflows so malformed text stays a syntax error.
    let mut magnitude = Some(0_u64);
    let mut prev_digit = false;
    for byte in digits.bytes() {
        match byte {
            b'0'..=b'9' => {
                magnitude =
                    magnitude.and_then(|n| n.checked_mul(10)?.checked_add(u64::from(byte - b'0')));
                prev_digit = true;
            }
            b'_' if prev_digit && matches!(syntax, Decimal::Source) => prev_digit = false,
            _ => return Err(InvalidDecimal),
        }
    }
    if !prev_digit {
        return Err(InvalidDecimal);
    }
    let magnitude = i128::from(magnitude.ok_or(OutOfRange(ty))?);
    BitVec::from_int(ty, if negative { -magnitude } else { magnitude }).map_err(|_| OutOfRange(ty))
}

impl Serialize for BitVecType {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(self)
    }
}

impl<'de> Deserialize<'de> for BitVecType {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        String::deserialize(d)?.parse().map_err(de::Error::custom)
    }
}

#[derive(Serialize, Deserialize)]
#[serde(rename = "BitVec", deny_unknown_fields)]
struct WireValue {
    #[serde(rename = "type")]
    ty: BitVecType,
    value: String,
}

impl Serialize for BitVec {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        WireValue { ty: self.ty(), value: self.to_int().to_string() }.serialize(s)
    }
}

impl<'de> Deserialize<'de> for BitVec {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let wire = if d.is_human_readable() {
            // Derived struct deserialization also accepts sequences. For JSON only
            // the tagged object is valid. Binary caches can use a positional struct.
            d.deserialize_map(WireObject)?
        } else {
            WireValue::deserialize(d)?
        };
        parse_decimal(wire.ty, &wire.value, Decimal::Wire).map_err(de::Error::custom)
    }
}

struct WireObject;

impl<'de> Visitor<'de> for WireObject {
    type Value = WireValue;

    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a fixed-width integer object with a `type` and a decimal string `value`")
    }

    fn visit_map<M: MapAccess<'de>>(self, fields: M) -> Result<Self::Value, M::Error> {
        WireValue::deserialize(MapAccessDeserializer::new(fields))
    }
}

#[cfg(test)]
mod tests;
