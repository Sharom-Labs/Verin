//! Bounded, stack-only intermediates for rounding arithmetic on short dyadics.
//! A failed range check declines to the ordinary arbitrary-precision path.

use verin_arithmetic::{ArithmeticError, Dyadic, Integer, Rounding};

use crate::arithmetic::Arithmetic;

pub(crate) fn binary(
    op: Arithmetic,
    a: &Dyadic,
    b: &Dyadic,
    precision: u64,
    rounding: Rounding,
) -> Option<Result<Dyadic, ArithmeticError>> {
    if !(1..=63).contains(&precision) {
        return None;
    }
    let left = i128::from(a.mantissa().to_i64()?);
    let right = i128::from(b.mantissa().to_i64()?);
    let ea = a.exponent();
    let eb = b.exponent();
    let (negative, magnitude, exponent, sticky) = match op {
        Arithmetic::Add | Arithmetic::Subtract => {
            let base = ea.min(eb);
            let l = align(left, ea.checked_sub(base)?)?;
            let r = align(right, eb.checked_sub(base)?)?;
            let n = match op {
                Arithmetic::Add => l.checked_add(r)?,
                _ => l.checked_sub(r)?,
            };
            (n < 0, n.unsigned_abs(), base, false)
        }
        Arithmetic::Multiply => {
            let n = left * right;
            (n < 0, n.unsigned_abs(), ea.checked_add(eb)?, false)
        }
        Arithmetic::Divide if right != 0 => {
            if left == 0 {
                return Some(Ok(Dyadic::ZERO));
            }
            let n = left.unsigned_abs();
            let d = right.unsigned_abs();
            // Keep at least two excess quotient bits, and remember any
            // remainder. Scaling is exact when the shift fits.
            let shift = (width(d) + precision as u32 + 2).saturating_sub(width(n));
            if shift >= 128 || n.leading_zeros() < shift {
                return None;
            }
            let n = n << shift;
            let exponent = ea.checked_sub(eb)?.checked_sub(i64::from(shift))?;
            let quotient = n / d;
            (
                (left < 0) != (right < 0),
                quotient,
                exponent,
                n != quotient * d,
            )
        }
        _ => return None,
    };
    Some(round(
        negative,
        magnitude,
        exponent,
        sticky,
        precision as u32,
        rounding,
    ))
}

fn align(value: i128, delta: i64) -> Option<i128> {
    if value == 0 {
        return Some(0);
    }
    if delta >= 127 {
        return None;
    }
    value.checked_mul(1i128 << delta)
}

fn width(value: u128) -> u32 {
    128 - value.leading_zeros()
}

fn round(
    negative: bool,
    magnitude: u128,
    exponent: i64,
    sticky: bool,
    bits: u32,
    mode: Rounding,
) -> Result<Dyadic, ArithmeticError> {
    if magnitude == 0 {
        return Ok(Dyadic::ZERO);
    }
    let shift = width(magnitude).saturating_sub(bits);
    let mut top = magnitude >> shift;
    let removed = magnitude - (top << shift);
    if removed != 0 || sticky {
        debug_assert!(shift > 0);
        let half = 1u128 << (shift - 1);
        let increase = match mode {
            Rounding::Nearest => removed > half || (removed == half && (sticky || top & 1 != 0)),
            Rounding::TowardZero => false,
            Rounding::TowardPositiveInfinity => !negative,
            Rounding::TowardNegativeInfinity => negative,
        };
        top += u128::from(increase);
    }
    // Strip a possible carry before conversion, keeping even a 63-bit
    // precision result in the inline signed integer representation.
    let trailing = top.trailing_zeros();
    let exponent = exponent
        .checked_add(i64::from(shift + trailing))
        .ok_or(ArithmeticError::ExponentOutOfRange)?;
    let small = (top >> trailing) as i64;
    Dyadic::from_parts(
        Integer::from_i64(if negative { -small } else { small }),
        exponent,
    )
}
