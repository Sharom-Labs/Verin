//! Decimal parsing and printing.

use cedar_arithmetic::{Integer, ParseIntegerError};
use cedar_execution::InterruptKind;

use crate::support::{
    CASES, Generator, MANY_CASES, assert_canonical, expired_run, from_limbs, integer, run,
    unexpired_run,
};

#[test]
fn prints_known_values() {
    assert_eq!(Integer::ZERO.to_decimal(), "0");
    assert_eq!(integer(-42).to_decimal(), "-42");
    assert_eq!(
        Integer::from_i64(i64::MIN).to_decimal(),
        "-9223372036854775808"
    );
    assert_eq!(
        Integer::from_u64(u64::MAX).to_decimal(),
        "18446744073709551615"
    );
    assert_eq!(integer(1 << 64).to_decimal(), "18446744073709551616");
    assert_eq!(
        integer(i128::MIN).to_decimal(),
        "-170141183460469231731687303715884105728"
    );
    // A chunk boundary with zeros inside: 10^19 and 10^38 + 1.
    assert_eq!(
        integer(10_000_000_000_000_000_000).to_decimal(),
        "10000000000000000000"
    );
    let expected = format!("1{}1", "0".repeat(37));
    assert_eq!(integer(10i128.pow(38) + 1).to_decimal(), expected);
}

#[test]
fn prints_a_multi_limb_power_of_two() {
    // 2^200, from Python's str(2**200).
    let value = from_limbs(false, &[0, 0, 0, 256]);
    assert_eq!(
        value.to_decimal(),
        "1606938044258990275541962092341162602522202993782792835301376"
    );
}

#[test]
fn parses_known_values() {
    assert_eq!(Integer::parse_decimal("0", &run()), Ok(Integer::ZERO));
    assert_eq!(Integer::parse_decimal("-0", &run()), Ok(Integer::ZERO));
    assert_eq!(Integer::parse_decimal("+17", &run()), Ok(integer(17)));
    assert_eq!(Integer::parse_decimal("000123", &run()), Ok(integer(123)));
    assert_eq!(
        Integer::parse_decimal("-9223372036854775808", &run()),
        Ok(Integer::from_i64(i64::MIN))
    );
    assert_eq!(
        Integer::parse_decimal("9223372036854775808", &run()),
        Ok(Integer::from_u64(1 << 63))
    );
    assert_eq!(
        Integer::parse_decimal("18446744073709551616", &run()),
        Ok(integer(1 << 64))
    );
    assert_eq!(
        Integer::parse_decimal("0000000000000000000000000000000000000000005", &run()),
        Ok(integer(5))
    );
}

#[test]
fn rejects_malformed_text_with_the_offending_position() {
    let cases = [
        ("", 0),
        ("-", 1),
        ("+", 1),
        ("12a3", 2),
        (" 1", 0),
        ("1 ", 1),
        ("1_000", 1),
        ("--1", 1),
        ("0x10", 1),
        ("١٢", 0),
        ("12345678901234567890123x", 23),
    ];
    for (text, position) in cases {
        assert_eq!(
            Integer::parse_decimal(text, &run()),
            Err(ParseIntegerError::Malformed { position }),
            "{text:?}"
        );
    }
}

#[test]
fn long_texts_stop_when_the_run_stops() {
    let text = "1".repeat(60);
    let error = Integer::parse_decimal(&text, &expired_run()).unwrap_err();
    match error {
        ParseIntegerError::Interrupted(interrupt) => {
            assert!(matches!(interrupt.kind, InterruptKind::TimeLimit { .. }));
        }
        ParseIntegerError::Malformed { .. } => panic!("well-formed text"),
    }
    // Short texts need no check, and a standing clock never stops a run.
    assert_eq!(
        Integer::parse_decimal("123", &expired_run()),
        Ok(integer(123))
    );
    assert_eq!(
        Integer::parse_decimal(&text, &unexpired_run()),
        Integer::parse_decimal(&text, &run())
    );
}

fn check_round_trip(generator: &mut Generator, max_limbs: usize) {
    let value = generator.integer(max_limbs);
    let text = value.to_decimal();
    let parsed = Integer::parse_decimal(&text, &run()).unwrap();
    assert_canonical(&parsed);
    assert_eq!(parsed, value);
}

#[test]
fn print_then_parse_is_the_identity() {
    let mut generator = Generator::new(20);
    for _ in 0..CASES {
        check_round_trip(&mut generator, 6);
    }
}

#[test]
#[ignore = "slow sweep"]
fn print_then_parse_is_the_identity_many() {
    let mut generator = Generator::new(21);
    for _ in 0..MANY_CASES {
        check_round_trip(&mut generator, 20);
    }
}

#[test]
fn matches_i128_formatting() {
    let mut generator = Generator::new(22);
    for _ in 0..CASES {
        let value = generator.i128_value();
        assert_eq!(integer(value).to_decimal(), value.to_string());
        assert_eq!(
            Integer::parse_decimal(&value.to_string(), &run()),
            Ok(integer(value))
        );
    }
}

#[test]
fn digit_count_grows_with_powers_of_ten() {
    let run = run();
    let ten = integer(10);
    for exponent in [18u32, 19, 20, 37, 38, 39, 57, 100] {
        let power = ten.power(exponent, &run).unwrap();
        let text = power.to_decimal();
        assert_eq!(text.len(), exponent as usize + 1);
        assert!(text.starts_with('1') && text[1..].bytes().all(|digit| digit == b'0'));
        assert_eq!(
            power.subtract(&Integer::ONE).to_decimal(),
            "9".repeat(exponent as usize)
        );
    }
}

/// Decimal digits by repeated floor division by 10^19: a reference that
/// shares no code path with the divide-and-conquer printer.
fn reference_decimal(value: &Integer) -> String {
    let run = run();
    let base = integer(10_000_000_000_000_000_000);
    let mut chunks = Vec::new();
    let mut rest = value.abs();
    while !rest.is_zero() {
        let (quotient, remainder) = rest.divide_floor(&base, &run).unwrap();
        chunks.push(remainder.to_i128().unwrap());
        rest = quotient;
    }
    let mut text = String::from(if value.signum() < 0 { "-" } else { "" });
    match chunks.pop() {
        None => text.push('0'),
        Some(top) => text.push_str(&top.to_string()),
    }
    while let Some(chunk) = chunks.pop() {
        text.push_str(&format!("{chunk:019}"));
    }
    text
}

#[test]
fn large_values_print_like_the_reference() {
    // Above the size where printing splits at powers of 10^19.
    let mut generator = Generator::new(23);
    for length in [26, 50] {
        let value = generator.integer_of_length(length);
        let text = value.to_decimal();
        assert_eq!(text, reference_decimal(&value));
        assert_eq!(Integer::parse_decimal(&text, &run()), Ok(value));
    }
}

#[test]
fn large_powers_of_ten_print_exactly() {
    let run = run();
    for exponent in [500u32, 1001] {
        let power = integer(10).power(exponent, &run).unwrap();
        assert_eq!(
            power.to_decimal(),
            format!("1{}", "0".repeat(exponent as usize))
        );
        let nines = power.subtract(&Integer::ONE);
        assert_eq!(
            nines.negate().to_decimal(),
            format!("-{}", "9".repeat(exponent as usize))
        );
    }
}

#[test]
#[ignore = "slow sweep"]
fn very_long_text_round_trips() {
    // Long enough for parsing to split at powers of 10^19 too.
    let mut generator = Generator::new(24);
    for length in [2500, 4000] {
        let value = generator.integer_of_length(length);
        let text = value.to_decimal();
        assert_eq!(Integer::parse_decimal(&text, &run()), Ok(value.clone()));
        let digits: String = (0..60_000)
            .map(|i| char::from(b'0' + (i * 7 % 10) as u8))
            .collect();
        let parsed = Integer::parse_decimal(&digits, &run()).unwrap();
        assert_eq!(parsed.to_decimal(), digits.trim_start_matches('0'));
    }
}
