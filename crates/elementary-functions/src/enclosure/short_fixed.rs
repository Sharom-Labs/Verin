//! Certified short fixed-point series for inverse angles and exp/log.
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
    let (value, error) = odd(p, true);
    // atan has slope <=1 on the starting ratio.
    let error = error + 1;
    if complement {
        Ok((pi_part(2, run)? - value, error + CONSTANT_ERROR))
    } else {
        Ok((value, error))
    }
}

/// Sum the odd atan or atanh series at the exact point p/2^BITS, p <= 2^(BITS-1).
fn odd(p: u128, alternating: bool) -> (i128, u64) {
    let square = multiply(p, p);
    let (mut power, mut value, mut i) = (p, 0i128, 0u64);
    while power != 0 {
        let part = (power / u128::from(2 * i + 1)) as i128;
        if alternating && !i.is_multiple_of(2) {
            value -= part;
        } else {
            value += part;
        }
        power = multiply(power, square);
        i += 1;
    }
    // The power recurrence has ratio <= 1/4, so the error stays below
    // three units; division adds one. The omitted tail is bounded by
    // the first omitted power times 4/3, hence is below four units.
    (value, 4 * i + 4)
}

/// Positive exact dyadics away from a near-one cancellation, or exact one.
pub(super) fn log(x: &Ball, bits: u64, run: &Run) -> Result<Option<Ball>> {
    if bits > 64 || !x.is_exact() || x.midpoint().signum() <= 0 {
        return Ok(None);
    }
    let (y, k) = super::logarithm::normalize(x.midpoint())?;
    let Some((n, d)) = aligned(&y, &Dyadic::ONE) else {
        return Ok(None);
    };
    let distance = n.abs_diff(d);
    if k == 0 && distance << 12 < d {
        return Ok(if distance == 0 {
            Some(Ball::from_dyadic(Dyadic::ZERO))
        } else {
            None
        });
    }
    // In [3/4, 3/2), |(y - 1)/(y + 1)| <= 1/5 and the slope of
    // twice atanh is less than 3. The transform costs at most 3 units.
    run.check()?;
    let (sum, error) = odd((distance << BITS) / (n + d), false);
    let mut value = if n < d { -2 * sum } else { 2 * sum };
    if k != 0 {
        let log2 = super::constants::logarithm_of_two(BITS, run)?
            .to_i128()
            .ok_or(ArithmeticError::NotDetermined)?;
        let offset = log2
            .checked_mul(i128::from(k))
            .ok_or(ArithmeticError::NotDetermined)?;
        value = value
            .checked_add(offset)
            .ok_or(ArithmeticError::NotDetermined)?;
    }
    let error = k
        .unsigned_abs()
        .checked_mul(CONSTANT_ERROR)
        .and_then(|base| base.checked_add(2 * error + 3))
        .ok_or(ArithmeticError::NotDetermined)?;
    Ok(Some(box_at(value, error)?))
}

/// Exponentiate a narrow ball near zero on the short grid without having
/// to expand a long midpoint mantissa for every term of the series.
pub(super) fn exp(x: &Ball, bits: u64, run: &Run) -> Result<Option<Ball>> {
    if !(8..=64).contains(&bits) || x.is_exact() {
        return Ok(None);
    }
    let m = x.midpoint();
    let r = x.radius();
    if m.abs() > Dyadic::power_of_two(-1) || r > &Dyadic::power_of_two(-(bits as i64)) {
        return Ok(None);
    }
    run.check()?;
    let p = super::fixed::from_dyadic(&m.abs(), BITS)
        .to_i128()
        .ok_or(ArithmeticError::NotDetermined)? as u128;
    let mut term = 1u128 << BITS;
    let mut value = term as i128;
    let mut i = 0u64;
    loop {
        i += 1;
        term = multiply(term, p) / u128::from(i);
        if term == 0 {
            break;
        }
        if m.is_negative() && !i.is_multiple_of(2) {
            value -= term as i128;
        } else {
            value += term as i128;
        }
    }
    // For i >= 2, the term ratio is <= 1/4, so the two truncations
    // keep the term error below three units. The first term is exact,
    // and the omitted tail is below four units. On [-5/8, 5/8],
    // exp's slope is <2 (bound its tail at 5/8 by a geometric sum).
    // Account for the midpoint truncation by two units and the input
    // radius by 2r, also covering both ends of the input ball.
    let center = box_at(value, 3 * i + 6)?;
    Ok(Some(super::balls::widen(
        center,
        &r.multiply_by_power_of_two(1)?,
    )?))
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
