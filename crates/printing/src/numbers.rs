//! Decimal output for integers, without a heap allocation for small values.

use cedar_kernel::{Integer, Rational};

pub(crate) fn is_negative(value: &Integer) -> bool {
    match value {
        Integer::Small(v) => *v < 0,
        Integer::Big { negative, .. } => *negative,
    }
}

pub(crate) fn is_one(value: &Integer) -> bool {
    matches!(value, Integer::Small(1 | -1))
}

/// `Some(n)` for a small integer.
pub(crate) fn small(value: &Integer) -> Option<i64> {
    match value {
        Integer::Small(v) => Some(*v),
        Integer::Big { .. } => None,
    }
}

/// Writes the integer, or its magnitude when `absolute` is set.
pub(crate) fn write_integer(out: &mut String, value: &Integer, absolute: bool) {
    match value {
        Integer::Small(v) => {
            if *v < 0 && !absolute {
                out.push('-');
            }
            write_unsigned(out, v.unsigned_abs());
        }
        Integer::Big { negative, .. } => {
            let text = value.to_decimal();
            let digits = text.strip_prefix('-').unwrap_or(&text);
            if *negative && !absolute {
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
