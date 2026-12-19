//! Certified fixed-point series for the common short real inverse angles.
//! The retained box kernels still supply branch handling and general inputs.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic, Integer};
use verin_execution::Run;

use super::constants::{CONSTANT_ERROR, pi};
use super::fixed::{Result, to_ball};

// Leave at least 16 absolute guard bits at the ordinary request. A short
// input ratio has at most 47 bits per part, so shifting it still fits u128.
const BITS: u64 = 80;
const PART: u128 = 1 << 47;

fn multiply(a: u128, b: u128) -> u128 {
    // a,b <= 2^BITS; split each at 40 bits. The omitted bottom of the
    // low product cannot carry through the two shifts.
    const HALF: u32 = BITS as u32 / 2;
    const MASK: u128 = (1 << HALF) - 1;
    let (ah, al) = (a >> HALF, a & MASK);
    let (bh, bl) = (b >> HALF, b & MASK);
    ah * bh + ((ah * bl + al * bh + ((al * bl) >> HALF)) >> HALF)
}

fn pi_part(shift: u64, run: &Run) -> Result<i128> {
    pi(BITS - shift, run)?
        .to_i128()
        .ok_or(ArithmeticError::NotDetermined)
}

fn box_at(value: i128, error: u64) -> Result<Ball> {
    to_ball(Integer::from_i128(value), error, -(BITS as i64))
}

fn aligned(a: &Dyadic, b: &Dyadic) -> Option<(u128, u128)> {
    let base = a.exponent().min(b.exponent());
    let part = |x: &Dyadic| {
        let mantissa = u128::from(x.mantissa().to_i64()?.unsigned_abs());
        if mantissa == 0 {
            return Some(0);
        }
        let shift = x.exponent().checked_sub(base)?;
        if shift >= 47 || mantissa >= PART >> shift {
            return None;
        }
        Some(mantissa << shift)
    };
    Some((part(a)?, part(b)?))
}

/// The principal arcsine or arccosine of an exact short real |x| <= 1/2.
pub(super) fn sin_cos(x: &Ball, bits: u64, cosine: bool, run: &Run) -> Result<Option<Ball>> {
    if bits > 64 || !x.is_exact() {
        return Ok(None);
    }
    let m = x.midpoint();
    let Some((n, d)) = aligned(m, &Dyadic::ONE) else {
        return Ok(None);
    };
    if 2 * n > d || (!cosine && n != 0 && (n << 12) < d) {
        return Ok(None);
    }
    run.check()?;
    if n == 0 && !cosine {
        return Ok(Some(Ball::from_dyadic(Dyadic::ZERO)));
    }
    let p = (n << BITS) / d;
    let square = multiply(p, p);
    let (mut term, mut value, mut i) = (p, 0, 0u64);
    while term != 0 {
        value += term;
        let k = u128::from(2 * i + 1);
        // Consecutive arcsine terms have ratio x² k² / ((k+1)(k+2)).
        term = multiply(term, square) * k * k / ((k + 1) * (k + 2));
        i += 1;
    }
    // At p/ONE the ratio is <= 1/4; truncating the square, product and
    // quotient contributes at most three fresh units per step. The term
    // error stays below four units and the omitted tail below six.
    // Moving from p/2^BITS to x contributes <2 units (slope <=2).
    let value = if m.is_negative() {
        -(value as i128)
    } else {
        value as i128
    };
    let error = 4 * i + 8;
    let (value, error) = if cosine {
        (pi_part(1, run)? - value, error + CONSTANT_ERROR)
    } else {
        (value, error)
    };
    Ok(Some(box_at(value, error)?))
}

/// atan(n/d) on the short grid, for 0 <= n <= d and both words < PART.
fn tangent(mut n: u128, mut d: u128, run: &Run) -> Result<(i128, u64)> {
    let complement = 2 * n >= d;
    if complement {
        // atan(n/d) = π/4 - atan((d-n)/(d+n)).
        (n, d) = (d - n, d + n);
    }
    let p = (n << BITS) / d;
    let square = multiply(p, p);
    let (mut power, mut value, mut i) = (p, 0i128, 0u64);
    while power != 0 {
        let part = (power / u128::from(2 * i + 1)) as i128;
        if i % 2 == 0 {
            value += part
        } else {
            value -= part
        }
        power = multiply(power, square);
        i += 1;
    }
    // The power recurrence has ratio <= 1/4, so its errors are below
    // three units; division adds one. The first omitted power is below
    // three units and atan has slope <=1 on the starting ratio.
    let error = 4 * i + 4;
    if complement {
        Ok((pi_part(2, run)? - value, error + CONSTANT_ERROR))
    } else {
        Ok((value, error))
    }
}

/// Exact short coordinates only. The origin, broad boxes and axes reached
/// through non-real arguments remain with the registered branch rules.
pub(super) fn angle(y: &Ball, x: &Ball, bits: u64, run: &Run) -> Result<Option<Ball>> {
    if bits > 64 || !y.is_exact() || !x.is_exact() {
        return Ok(None);
    }
    let (y, x) = (y.midpoint(), x.midpoint());
    let Some((a, b)) = aligned(y, x) else {
        return Ok(None);
    };
    if (a == 0 && b == 0) || (!x.is_negative() && a != 0 && a << 12 < b) {
        return Ok(None);
    }
    run.check()?;
    if a == 0 && !x.is_negative() {
        return Ok(Some(Ball::from_dyadic(Dyadic::ZERO)));
    }
    let (mut value, mut error) = tangent(a.min(b), a.max(b), run)?;
    if a > b {
        let half = pi_part(1, run)?;
        value = if x.is_negative() {
            half + value
        } else {
            half - value
        };
        error += CONSTANT_ERROR;
    } else if x.is_negative() {
        value = pi_part(0, run)? - value;
        error += CONSTANT_ERROR;
    }
    Ok(Some(box_at(
        if y.is_negative() { -value } else { value },
        error,
    )?))
}
