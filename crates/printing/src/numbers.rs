//! Decimal output for integers, without a heap allocation for small values.

use verin_kernel::{Integer, Rational};

pub(crate) fn is_negative(value: &Integer) -> bool {
    value.is_negative()
}

pub(crate) fn is_one(value: &Integer) -> bool {
    matches!(value.to_i64(), Some(1 | -1))
}

/// `Some(n)` for a small integer.
pub(crate) fn small(value: &Integer) -> Option<i64> {
    value.to_i64()
}

/// Writes the integer, or its magnitude when `absolute` is set.
pub(crate) fn write_integer(out: &mut String, value: &Integer, absolute: bool) {
    match value.to_i64() {
        Some(v) => {
            if v < 0 && !absolute {
                out.push('-');
            }
            write_unsigned(out, v.unsigned_abs());
        }
        None => {
            let text = value.to_decimal();
            let digits = text.strip_prefix('-').unwrap_or(&text);
            if value.is_negative() && !absolute {
                out.push('-');
            }
            out.push_str(digits);
        }
    }
}

/// Writes the digits of `value` mapped through `digit` (for superscripts).
pub(crate) fn write_unsigned_mapped(out: &mut String, value: u64, digit: fn(u8) -> char) {
    let mut buffer = [0u8; 20];
    let mut position = buffer.len();
    let mut rest = value;
    loop {
        position -= 1;
        buffer[position] = (rest % 10) as u8;
        rest /= 10;
        if rest == 0 {
            break;
        }
    }
    for &d in &buffer[position..] {
        out.push(digit(d));
    }
}

pub(crate) fn write_unsigned(out: &mut String, value: u64) {
    write_unsigned_mapped(out, value, |d| char::from(b'0' + d));
}

/// `p/q` (or `|p|/q` when `absolute`).
pub(crate) fn write_fraction(out: &mut String, value: &Rational, absolute: bool) {
    write_integer(out, value.numerator(), absolute);
    out.push('/');
    write_integer(out, value.denominator(), false);
}
