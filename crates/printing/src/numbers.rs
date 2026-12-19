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
        None => write_wide_integer(out, value, absolute),
    }
}

// A bounded stack path for magnitudes too wide for a word but too short
// to need the arithmetic layer's divide-and-conquer decimal conversion.
const STACK_LIMBS: usize = 8;
const DECIMAL_BASE: u128 = 10_000_000_000_000_000_000;
const DECIMAL_WIDTH: usize = 19;

const DIGIT_PAIRS: [[u8; 2]; 100] = {
    let mut pairs = [[0; 2]; 100];
    let mut i = 0;
    while i < 100 {
        pairs[i] = [b'0' + (i / 10) as u8, b'0' + (i % 10) as u8];
        i += 1;
    }
    pairs
};

/// Right-align the unpadded decimal form in a buffer of at least 19 bytes
/// (20 when the full `u64` range is needed). The caller can retain padding.
fn fill_digits(buffer: &mut [u8], mut word: u64) -> usize {
    let mut end = buffer.len();
    while word >= 100 {
        let pair = DIGIT_PAIRS[(word % 100) as usize];
        word /= 100;
        end -= 2;
        buffer[end..end + 2].copy_from_slice(&pair);
    }
    if word < 10 {
        end -= 1;
        buffer[end] = b'0' + word as u8;
    } else {
        end -= 2;
        buffer[end..end + 2].copy_from_slice(&DIGIT_PAIRS[word as usize]);
    }
    end
}

fn write_wide_integer(out: &mut String, value: &Integer, absolute: bool) {
    if value.is_negative() && !absolute {
        out.push('-');
    }
    let limbs = value.magnitude_limbs();
    if limbs.len() > STACK_LIMBS {
        let text = value.to_decimal();
        out.push_str(text.strip_prefix('-').unwrap_or(&text));
        return;
    }
    let mut storage = [0; STACK_LIMBS];
    let mut active = &mut storage[..limbs.len()];
    active.copy_from_slice(&limbs);
    // Each 64-bit limb needs at most 20 decimal digits. Work backwards
    // into a single buffer so the whole magnitude is appended once.
    let mut digits = [b'0'; (20 * STACK_LIMBS).div_ceil(DECIMAL_WIDTH) * DECIMAL_WIDTH];
    let mut start = digits.len();
    while !active.is_empty() {
        let mut remainder = 0u128;
        for limb in active.iter_mut().rev() {
            let word = (remainder << 64) | u128::from(*limb);
            let quotient = word / DECIMAL_BASE;
            *limb = quotient as u64;
            remainder = word - DECIMAL_BASE * quotient;
        }
        while active.last() == Some(&0) {
            let length = active.len() - 1;
            active = &mut active[..length];
        }
        start -= DECIMAL_WIDTH;
        let end = fill_digits(&mut digits[start..start + DECIMAL_WIDTH], remainder as u64);
        if active.is_empty() {
            start += end;
        }
    }
    out.push_str(std::str::from_utf8(&digits[start..]).expect("decimal digits are ASCII"));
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
    let mut digits = [0; 20];
    let start = fill_digits(&mut digits, value);
    out.push_str(std::str::from_utf8(&digits[start..]).expect("decimal digits are ASCII"));
}

/// `p/q` (or `|p|/q` when `absolute`).
pub(crate) fn write_fraction(out: &mut String, value: &Rational, absolute: bool) {
    write_integer(out, value.numerator(), absolute);
    out.push('/');
    write_integer(out, value.denominator(), false);
}
