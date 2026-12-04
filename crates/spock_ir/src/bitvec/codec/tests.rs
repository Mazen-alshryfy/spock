use super::*;
use ParseBitVecError::{InvalidDecimal, OutOfRange, UnknownType};
use serde::de::value::{Error, MapDeserializer};

fn read_object<'a>(fields: impl IntoIterator<Item = (&'a str, &'a str)>) -> Result<BitVec, Error> {
    BitVec::deserialize(MapDeserializer::new(fields.into_iter()))
}

#[test]
fn all_type_bounds_round_trip_as_source_and_wire() {
    for name in ["u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64"] {
        let ty: BitVecType = name.parse().unwrap();
        assert_eq!(ty.to_string(), name);
        let (min, max) = ty.bounds();
        for n in [min, 0, max] {
            let v = BitVec::from_int(ty, n).unwrap();
            let decimal = n.to_string();
            let literal = format!("{n}{name}");
            assert_eq!(v.to_string(), literal);
            assert_eq!(literal.parse::<BitVec>(), Ok(v));
            assert_eq!(read_object([("value", decimal.as_str()), ("type", name)]).unwrap(), v);
        }
        for n in [min - 1, max + 1] {
            assert_eq!(format!("{n}{name}").parse::<BitVec>(), Err(OutOfRange(ty)));
            assert!(read_object([("type", name), ("value", n.to_string().as_str())]).is_err());
        }
    }
}

#[test]
fn source_accepts_decimal_separators_and_signed_minima() {
    for (s, expected, raw) in [
        ("18_446_744_073_709_551_615u64", "18446744073709551615u64", u64::MAX),
        ("-9_223_372_036_854_775_808i64", "-9223372036854775808i64", 1 << 63),
        ("-1_28i8", "-128i8", 128),
        ("00_01u8", "1u8", 1),
    ] {
        let v: BitVec = s.parse().unwrap();
        assert_eq!(v.to_string(), expected);
        assert_eq!(v.bits(), raw);
    }
    for s in ["+1i8", "--1i8", "_1i8", "1_i8", "1__2i8", " 1i8", "1.0i8", "1e0i8", "１i8", "-i8"] {
        assert_eq!(s.parse::<BitVec>(), Err(InvalidDecimal), "{s}");
    }
    for s in ["1", "1U8", "1i08", "1u128", "1u8x", "1u8 "] {
        assert_eq!(s.parse::<BitVec>(), Err(UnknownType), "{s}");
    }
}

#[test]
fn wire_rejects_noncanonical_or_out_of_range_decimals() {
    let ty = "i64".parse().unwrap();
    for s in
        ["", "-", "+1", "--1", "-0", "01", "-01", "1_000", " 1", "1 ", "1.0", "1e0", "0xff", "１"]
    {
        assert_eq!(parse_decimal(ty, s, Decimal::Wire), Err(InvalidDecimal), "{s}");
    }
    for s in
        ["9223372036854775808", "-9223372036854775809", "340282366920938463463374607431768211456"]
    {
        assert_eq!(parse_decimal(ty, s, Decimal::Wire), Err(OutOfRange(ty)), "{s}");
    }
}

#[test]
fn wire_requires_exactly_the_type_and_value_fields() {
    for fields in [
        &[("type", "u8")][..],
        &[("value", "1")],
        &[("type", "u8"), ("value", "1"), ("bits", "1")],
        &[("type", "u8"), ("type", "i8"), ("value", "1")],
        &[("type", "u8"), ("value", "1"), ("value", "2")],
        &[("type", "Int"), ("value", "1")],
        &[("type", "u8"), ("value", "-1")],
    ] {
        assert!(read_object(fields.iter().copied()).is_err(), "{fields:?}");
    }
}
