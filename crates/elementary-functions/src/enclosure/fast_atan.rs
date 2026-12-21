//! Runtime high-precision arctangent and principal point angle.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic, Integer, Rounding};
use verin_execution::Run;

use super::balls::{GUARD, relative_bits, scale, widen};
use super::constants::{CONSTANT_ERROR, pi, pi_ball};
use super::fast_quotient::quotient;
use super::fast_series;
use super::fixed::{Result, bits, from_dyadic, power_of_two, shift_right, to_ball};
use super::point_angle::{Axis, choose};

pub(super) const THRESHOLD: u64 = 2_048;

pub(super) fn atan(t: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    super::intervals::check(t)?;
    let m = t.midpoint();
    if m.is_zero() {
        return Ball::new(Dyadic::ZERO, t.radius());
    }
    let scale = precision + GUARD + relative_bits(m, precision);
    if scale > 1 << 20 {
        return Err(ArithmeticError::NotDetermined);
    }
    if precision >= 8_192
        && let Some(ball) = short_ratio(m, &Dyadic::ONE, precision, run)?
    {
        return widen(ball, t.radius());
    }
    let abs = m.abs();
    let reciprocal = abs > Dyadic::ONE;
    let x = if reciprocal {
        Dyadic::ONE
            .divide_rounded(&abs, scale, Rounding::TowardNegativeInfinity, run)?
            .0
    } else {
        abs
    };
    let (mut result, mut error) = reduced(&from_dyadic(&x, scale), scale, run)?;
    if reciprocal {
        result = pi(scale - 1, run)?.subtract(&result);
        error += CONSTANT_ERROR + 1; // reciprocal rounding before truncation
    }
    if m.is_negative() {
        result = result.negate();
    }
    widen(to_ball(result, error + 1, -(scale as i64))?, t.radius())
}

/// For x in [1/2, 1], atan(x) = π/4 + atan((x-1)/(1+x)).
fn reduced(x: &Integer, scale: u64, run: &Run) -> Result<(Integer, u64)> {
    if x < &power_of_two(scale - 1) {
        return atan_series(x, scale, run);
    }
    let unit = power_of_two(scale);
    let v = quotient(&x.subtract(&unit), &x.add(&unit), scale, run)?;
    let (sum, error) = atan_series(&v, scale, run)?;
    Ok((pi(scale - 2, run)?.add(&sum), error + CONSTANT_ERROR + 1))
}

fn atan_series(x: &Integer, scale: u64, run: &Run) -> Result<(Integer, u64)> {
    if scale >= 8_192
        && let Some(value) = short_square(x, scale, run)?
    {
        return Ok(value);
    }
    if scale < 16_384 || bits(x) + 24 < scale {
        return reduced_series(x, scale, run);
    }
    let mut width = 2_048;
    let (mut angle, mut error) = reduced_series(&shift_right(x, scale - width), width, run)?;
    while width < scale {
        // The previous input was truncated by <1 old unit. For the
        // small angle difference h, |tan(h)| <= 2|h|. Keeping
        // the cubic term of atan(tan(h)) gives a fifth-order tail.
        let accurate = width - bits(&Integer::from_u64(2 * (error + 1)));
        let next = super::fixed::refinement_width(accurate, scale);
        angle = angle.shift_left(next - width);
        let arg = shift_right(x, scale - next);
        let (s, c, e) = super::fast_trigonometric::burst_pair(&angle, next, run)?;
        let n = arg.multiply(&c, run)?.subtract(&s.shift_left(next));
        let d = c.shift_left(next).add(&arg.multiply(&s, run)?);
        // tan(atan(x) - angle) = (x cos(angle) - sin(angle)) /
        // (cos(angle) + x sin(angle)). Here |x|, |angle| <= 1/2,
        // so the exact denominator is >= 5/8 and the computed one
        // is >= 1/2. Each of n and d (on their common grid) has
        // error <= 3e/2 in output units. The small tangent is < 1,
        // so their quotient is within 6e units, plus its rounding.
        let delta = super::fast_quotient::approximate(&n.abs(), &d, next, run)?;
        let square = shift_right(&delta.multiply(&delta, run)?, next);
        let cube = shift_right(&delta.multiply(&square, run)?, next);
        let correction = delta.subtract(&super::fast_quotient::short(&cube, 3));
        angle = if n.is_negative() {
            angle.subtract(&correction)
        } else {
            angle.add(&correction)
        };
        // The cubic polynomial is 1-Lipschitz on [-1,1]. Two
        // products and a short division contribute at most 3 units;
        // include one for the Taylor tail and two for the quotient.
        error = 6 * e + 7;
        width = next;
    }
    Ok((angle, error))
}

/// For an argument whose square is close to a
/// reciprocal power of two, avoid computing sine and cosine refinements.
fn short_square(x: &Integer, scale: u64, run: &Run) -> Result<Option<(Integer, u64)>> {
    // The short path only considers arguments with magnitudes in [1/32, 1/2).
    if bits(x) + 4 < scale || bits(x) >= scale {
        return Ok(None);
    }
    let square = shift_right(&x.multiply(x, run)?, scale);
    let high = bits(&square);
    let below = square.subtract(&power_of_two(high - 1));
    let above = square.subtract(&power_of_two(high));
    let (exp, offset) = if bits(&below) <= 64 {
        (high - 1, below)
    } else if bits(&above) <= 64 {
        (high, above)
    } else {
        return Ok(None);
    };
    let d = scale - exp;
    let (mut f, error) = super::fast_constants::reciprocal_square_atan(d, scale, run)?;
    // atan(x) = x F(x²), F(u) = ∫_0^1 dt/(1+u t²).
    // F'(q) = (1/(1+q) - F(q))/(2q), where q = 2^-d.
    // 0 <= F''(u) <= 2/5 for u >= 0, so a linear correction with
    // |offset| < 2^64 at scale >=8192 leaves less than one grid unit.
    // The derivative's grid error is <= 2^d*(error+1), small enough
    // that multiplying it by the offset adds less than one unit.
    let inverse = super::fast_quotient::short(&power_of_two(scale + d), (1 << d) + 1);
    let derivative = inverse.subtract(&f).shift_left(d - 1);
    f = f.add(&shift_right(&offset.multiply(&derivative, run)?, scale));
    // Truncating the square costs <1 unit since |F'| <= 1/3.
    let value = shift_right(&x.multiply(&f, run)?, scale);
    Ok(Some((value, error + 5)))
}

/// Halve angles whose Taylor series would otherwise have a long tail.
/// At very high precision, a few more roots are cheaper than repeatedly
/// dividing a working-width integer for each of the original terms.
fn reduced_series(x: &Integer, scale: u64, run: &Run) -> Result<(Integer, u64)> {
    let (max_halvings, target) = if scale >= 8_192 { (6, 7) } else { (2, 3) };
    if x.bit_length() + target < scale {
        return fast_series::odd(x, scale, true, run);
    }
    let unit = power_of_two(scale);
    let unit_square = power_of_two(2 * scale);
    let mut x = x.clone();
    let mut halvings = 0;
    while halvings < max_halvings && x.bit_length() + target >= scale {
        // atan(x) = 2 atan(x / (1 + sqrt(1 + x^2))). On the fixed
        // grid the floor root differs by less than one unit, and the
        // slope of x / (1 + root) in root has magnitude at most 1/8.
        // Including division rounding the reduced argument is within
        // two units; atan is 1-Lipschitz.
        let square = x.multiply(&x, run)?;
        let (root, _) = super::fast_root::floor_root(&unit_square.add(&square), run)?;
        x = quotient(&x, &unit.add(&root), scale, run)?;
        halvings += 1;
    }
    let (sum, error) = fast_series::odd(&x, scale, true, run)?;
    let inherited = 4 * ((1 << halvings) - 1);
    Ok((sum.shift_left(halvings), (error << halvings) + inherited))
}

/// Keep a short dyadic quotient exact through the reciprocal and π/4
/// reductions. This is optional: full-width mantissas still use the fixed
/// point path. Signs are restored only after evaluating the positive ratio.
fn short_ratio(n: &Dyadic, d: &Dyadic, precision: u64, run: &Run) -> Result<Option<Ball>> {
    if n.is_zero() {
        return Ok(Some(super::balls::zero()));
    }
    let (Some(a), Some(b)) = (n.mantissa().to_i64(), d.mantissa().to_i64()) else {
        return Ok(None);
    };
    let shift = i128::from(n.exponent()) - i128::from(d.exponent());
    if !(-8..=8).contains(&shift) || a.unsigned_abs() > 255 || b.unsigned_abs() > 255 || b == 0 {
        return Ok(None);
    }
    let mut a = a.unsigned_abs() << shift.max(0) as u32;
    let mut b = b.unsigned_abs() << (-shift).max(0) as u32;
    let inverse = a > b;
    if inverse {
        std::mem::swap(&mut a, &mut b);
    }
    let quarter = 2 * a >= b;
    let (mut p, mut q) = if quarter { (b - a, a + b) } else { (a, b) };
    let (mut u, mut v) = (p, q);
    while v != 0 {
        (u, v) = (v, u % v);
    }
    p /= u;
    q /= u;
    if q > 255 {
        return Ok(None);
    }
    // Eight extra bits cover the smallest nonzero supported ratio.
    let scale = precision + GUARD + 8;
    let mut value = if p == 0 {
        Integer::ZERO
    } else {
        super::fast_constants::short_odd_ratio(p, q, scale, true, run)?
    };
    let mut error = 4;
    if quarter && inverse {
        value = pi(scale - 2, run)?.add(&value);
        error += CONSTANT_ERROR;
    } else if quarter || inverse {
        let shift = if quarter { 2 } else { 1 };
        value = pi(scale - shift, run)?.subtract(&value);
        error += CONSTANT_ERROR;
    }
    if n.is_negative() != d.is_negative() {
        value = value.negate();
    }
    Ok(Some(to_ball(value, error, -(scale as i64))?))
}

fn slope(n: &Ball, d: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    if precision >= 8_192
        && n.radius().is_zero()
        && d.radius().is_zero()
        && let Some(angle) = short_ratio(n.midpoint(), d.midpoint(), precision, run)?
    {
        return Ok(angle);
    }
    atan(
        &super::fast_quotient::divide_ball(n, d, precision, run)?,
        precision,
        run,
    )
}

pub(super) fn angle(y: &Ball, x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    if precision < THRESHOLD {
        return super::point_angle::point_angle(y, x, precision, run);
    }
    super::intervals::check(y)?;
    super::intervals::check(x)?;
    let quadrant = choose(y, x)?;
    match quadrant {
        Axis::Vertical(up) => {
            let half = scale(&pi_ball(precision, run)?, -1)?;
            let offset = if up { half } else { half.negate() };
            offset.subtract(&slope(x, y, precision, run)?, precision)
        }
        _ => {
            let slope = slope(y, x, precision, run)?;
            match quadrant {
                Axis::Right => Ok(slope),
                Axis::Above => slope.add(&pi_ball(precision, run)?, precision),
                Axis::Below => slope.subtract(&pi_ball(precision, run)?, precision),
                Axis::Vertical(_) => unreachable!(),
            }
        }
    }
}
