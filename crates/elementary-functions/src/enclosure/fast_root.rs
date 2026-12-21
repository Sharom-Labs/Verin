//! Directed square roots for numerical evaluation, separate from the
//! extracted enclosure and integer square-root kernels.

use verin_arithmetic::{ArithmeticError, Ball, Dyadic, Integer, Rounding};
use verin_execution::Run;

use super::balls::{hull, scale, widen, zero};
use super::complex::Complex;
use super::fixed::Result;
use super::intervals::{is_real, lower, positive, root_input, square, upper};

pub(super) const THRESHOLD: u64 = 2_048;

/// Floor sqrt and exactness, obtained from the exact remainder.
pub(super) fn floor_root(n: &Integer, run: &Run) -> Result<(Integer, bool)> {
    let (root, remainder) = root_remainder(n, run)?;
    Ok((root, remainder.is_zero()))
}

/// Keep the low `bits` of a nonnegative radicand without constructing
/// and subtracting a copy of the complementary high part.
fn low_bits(n: &Integer, bits: u64) -> Integer {
    let limbs = n.magnitude_limbs();
    let full = (bits / 64) as usize;
    let top = bits % 64;
    let mut low = limbs[..full].to_vec();
    if top != 0 {
        low.push(limbs[full] & ((1 << top) - 1));
    }
    Integer::from_sign_and_limbs(false, low)
}

fn root_remainder(n: &Integer, run: &Run) -> Result<(Integer, Integer)> {
    let length = n.bit_length();
    if length <= 128 {
        let limbs = n.magnitude_limbs();
        let value = u128::from(limbs.first().copied().unwrap_or(0))
            | (u128::from(limbs.get(1).copied().unwrap_or(0)) << 64);
        let root = value.isqrt();
        return Ok((
            Integer::from_u64(root as u64),
            Integer::from_i128((value - root * root) as i128),
        ));
    }
    let (s, q, rem, k) = dense_lift(n, run)?;
    let residual = rem.shift_left(k + 1).add(&low_bits(n, k + 1));
    finish_lift(&s, q, residual, k, run)
}

fn dense_lift(n: &Integer, run: &Run) -> Result<(Integer, Integer, Integer, u64)> {
    run.check()?;
    let k = lift_bits(n.bit_length());
    let (s, r) = root_remainder(&n.shift_right_toward_zero(2 * k), run)?;
    // For B=2^k, n=(s²+r)B²+low. Reuse r instead of rebuilding s².
    // Strip the factor 2B from the Newton division by 2sB.
    let low = low_bits(n, 2 * k);
    let dividend = r.shift_left(k - 1).add(&low.shift_right_toward_zero(k + 1));
    let (q, rem) = lift_divide(&dividend, &s, run)?;
    Ok((s, q, rem, k))
}

fn dense_midpoint(n: &Integer, exact: bool, run: &Run) -> Result<(Integer, u64)> {
    if exact || n.bit_length() <= 128 {
        let (s, exact) = floor_root(n, run)?;
        return Ok((s, u64::from(!exact)));
    }
    let (s, q, _, k) = dense_lift(n, run)?;
    // As with the sparse lift, Newton overshoots by <1 because
    // 0 <= sqrt(n)−sB < B and 2sB >= B². Flooring this iterate
    // already yields an enclosure centre within one unit of sqrt(n).
    Ok((append_correction(&s, &q, k), 1))
}

/// One stack lift beyond the native square root. Splitting a radicand
/// of at most 252 bits leaves at most 127 bits in the initial radicand,
/// and the final root has at most 126 bits. Its remainder, the
/// correction square, and both sides of their comparison fit in u128.
fn stack_shifted_root(word: u64, shift: u64, bits: u64) -> (u128, u128) {
    if bits <= 128 {
        let n = u128::from(word) << shift;
        let s = n.isqrt();
        (s, n - s * s)
    } else {
        let k = bits.div_ceil(2) / 2;
        let n = u128::from(word) << (shift - 2 * k);
        let s = n.isqrt();
        let numerator = (n - s * s) << (k - 1);
        let q = numerator / s;
        let y = (s << k) + q;
        let remainder_term = (numerator % s) << (k + 1);
        let square = q * q;
        if remainder_term < square {
            (y - 1, (y << 1) - 1 - (square - remainder_term))
        } else {
            (y, remainder_term - square)
        }
    }
}

const STACK_RADICAND_BITS: u64 = 252;

/// Integer square root and remainder of `word * 2^shift`. A short
/// dyadic's scaled radicand has only one nonzero word; keep its trailing
/// zeros implicit, and return the remainder so each lift reuses `n-s²`.
fn shifted_root(word: u64, shift: u64, run: &Run) -> Result<(Integer, Integer)> {
    let bits = u64::from(64 - word.leading_zeros()) + shift;
    if bits <= STACK_RADICAND_BITS {
        let (s, r) = stack_shifted_root(word, shift, bits);
        return Ok((Integer::from_i128(s as i128), Integer::from_i128(r as i128)));
    }
    run.check()?;
    let k = lift_bits(bits);
    let (s, r) = shifted_root(word, shift - 2 * k, run)?;
    // Write B=2^k and n=(s²+r)B². The correction q is the exact
    // floor of rB/(2s), so y=sB+q floors the Newton step from sB.
    // Since sB <= sqrt(n) < sB+B and 2sB >= B², the Newton step
    // overestimates sqrt(n) by <1. The single possible excess is
    // detected by n-y² = 2B·rem - q², where rem = (rB/2) mod s.
    let (q, rem) = lift_divide(&r.shift_left(k - 1), &s, run)?;
    finish_lift(&s, q, rem.shift_left(k + 1), k, run)
}

/// The Newton iterate from sB exceeds sqrt(n) by less than one unit:
/// sqrt(n)-sB < B and 2sB >= B². Flooring can overshoot by only one.
fn finish_lift(
    seed: &Integer,
    q: Integer,
    residual: Integer,
    k: u64,
    run: &Run,
) -> Result<(Integer, Integer)> {
    let y = append_correction(seed, &q, k);
    let residual = residual.subtract(&q.multiply_wide(&q, run)?);
    if residual.is_negative() {
        let remainder = residual.add(&y.shift_left(1)).subtract(&Integer::ONE);
        Ok((y.subtract(&Integer::ONE), remainder))
    } else {
        Ok((y, residual))
    }
}

/// When the lift split is limb aligned and the correction fits below
/// it, the addition has no carry. Write only the final root instead of
/// allocating a shifted root with zero limbs and then adding to it.
fn append_correction(root: &Integer, correction: &Integer, shift: u64) -> Integer {
    if shift.is_multiple_of(64) && correction.bit_length() <= shift {
        let lower = correction.magnitude_limbs();
        let upper = root.magnitude_limbs();
        let split = (shift / 64) as usize;
        let mut words = Vec::with_capacity(split + upper.len());
        words.extend_from_slice(&lower);
        words.resize(split, 0);
        words.extend_from_slice(&upper);
        Integer::from_sign_and_limbs(false, words)
    } else {
        root.shift_left(shift).add(correction)
    }
}

fn lift_bits(bits: u64) -> u64 {
    let half = bits.div_ceil(2) / 2;
    // At wide sizes, keep the split on limb boundaries without making
    // the correction larger. This saves the shifts across limb edges.
    if half >= 128 { half / 64 * 64 } else { half }
}

const WIDE_POINT_BITS: u64 = 32_768;

/// One Newton lift for the final enclosure. There is no next step that
/// needs the remainder, so account for the possible excess of the Newton
/// step in the radius, without squaring the correction.
fn enclose_shifted(word: u64, shift: u64, bits: u64, run: &Run) -> Result<(Integer, u64)> {
    run.check()?;
    let k = lift_bits(bits);
    let (s, r) = shifted_root(word, shift - 2 * k, run)?;
    let (q, _) = lift_divide(&r.shift_left(k - 1), &s, run)?;
    Ok((append_correction(&s, &q, k), 1))
}

/// Square root of a nonsquare short dyadic through a reciprocal-root
/// iteration. Products at a lift use only the old precision and its
/// short residual; multiplication by the exact short input gives sqrt.
fn reciprocal_short_root(word: u64, exponent: i64, precision: u64, run: &Run) -> Result<Ball> {
    let length = u64::from(64 - word.leading_zeros());
    let d = length + (((exponent as u64) ^ length) & 1);
    let m = Integer::from_u64(word);
    let mut width = 31;
    let mut r = Integer::from_u64(((1u128 << (2 * width + d)) / u128::from(word)).isqrt() as u64);
    // This normalization places the root in
    // [1/2, 1). Reserve one more bit to
    // put the radius on the same physical grid as the ordinary lift.
    let goal = precision + 3;
    while width < goal {
        run.check()?;
        let mut next = goal;
        while next > 2 * width - 8 {
            next = next.div_ceil(2) + 4;
        }
        let square = r.multiply(&r, run)?.multiply(&m, run)?;
        let residual = super::fixed::power_of_two(2 * width + d).subtract(&square);
        let shift = 3 * width + d + 1 - next;
        let correction = r.multiply(&residual, run)?.shift_right_toward_zero(shift);
        r = r.shift_left(next - width).add(&correction);
        width = next;
    }
    // a=m/2^d lies in [1/4,1), so the initial inverse-root error
    // is <1 grid unit. The exact Newton map has error
    // (a/2)·|r-r*|²·(r+2r*) < 4|r-r*|² at every step. Thus an
    // old error of two units contracts to <1 new unit before the
    // truncation, and the integer r stays within two units.
    // Multiplication by a contracts the error; its rounding adds one.
    let root = r.multiply(&m, run)?.shift_right_toward_zero(d);
    let grid = (i128::from(exponent) + i128::from(d)) / 2 - i128::from(goal);
    let grid = i64::try_from(grid).map_err(|_| ArithmeticError::ExponentOutOfRange)?;
    super::fixed::to_ball(root, 3, grid)
}

/// The root grid and the shift of the radicand on its square grid.
fn point_grid(exponent: i64, length: u64, precision: u64) -> (i128, i128) {
    let top = i128::from(exponent) + i128::from(length);
    let grid = (top - 1).div_euclid(2) - i128::from(precision);
    (grid, i128::from(exponent) - 2 * grid)
}

/// A short positive root whose ordinary bracket is one cell on the
/// `2^-60` grid. Return its odd midpoint without constructing a box.
pub(super) fn point_cell(word: i64, exponent: i64, precision: u64) -> Option<i64> {
    if word <= 0 || precision > 64 {
        return None;
    }
    let length = u64::from(64 - word.leading_zeros());
    let (grid, shift) = point_grid(exponent, length, precision);
    if grid != -60 || shift < 0 || i128::from(length) + shift > 124 {
        return None;
    }
    let shift = shift as u64;
    let (root, remainder) = stack_shifted_root(word as u64, shift, length + shift);
    // An exact root remains an exact point on the ordinary path.
    (remainder != 0).then_some((2 * root + 1) as i64)
}

fn point(x: &Dyadic, precision: u64, run: &Run) -> Result<Ball> {
    point_on_grid(x, precision, true, run)
}

fn point_on_grid(x: &Dyadic, precision: u64, exact: bool, run: &Run) -> Result<Ball> {
    if x.is_zero() {
        return Ok(zero());
    }
    if x.is_negative() || precision > 1 << 20 {
        return Err(ArithmeticError::NotDetermined);
    }
    // Choose a grid with at least `precision` significant root bits.
    // Taking floor of the scaled radicand before taking floor sqrt does
    // not move the answer across an integer square.
    let (exponent, shift) = point_grid(x.exponent(), x.mantissa().bit_length(), precision);
    let exponent = i64::try_from(exponent).map_err(|_| ArithmeticError::ExponentOutOfRange)?;
    let (root, radius) = if shift >= 0
        && let Some(word) = x.mantissa().to_i64()
    {
        let width = x.mantissa().bit_length() + shift as u64;
        let word = word as u64;
        if width <= STACK_RADICAND_BITS {
            let (root, remainder) = stack_shifted_root(word, shift as u64, width);
            if remainder != 0
                && root < 1 << 62
                && let Some(half_grid) = exponent.checked_sub(1)
            {
                // The floor and its successor bracket the true root.
                // Centre between them to keep one grid unit of width,
                // without allocating a larger mantissa to hold the half.
                let midpoint =
                    Dyadic::from_parts(Integer::from_i64((2 * root + 1) as i64), half_grid)?;
                return Ball::new(midpoint, &Dyadic::power_of_two(half_grid));
            }
            let midpoint = super::short_series::dyadic_from_stack(root as i128, exponent)?;
            return if remainder == 0 {
                Ok(Ball::from_dyadic(midpoint))
            } else {
                Ball::new(midpoint, &Dyadic::power_of_two(exponent))
            };
        }
        // A normalized dyadic has odd mantissa. If both parts admit an
        // exact root, return it directly rather than allocating a mantissa
        // padded to the requested precision only to strip those zeros.
        if x.exponent() % 2 == 0 {
            let exact = word.isqrt();
            if exact * exact == word {
                run.check()?;
                let root = Dyadic::from_parts(Integer::from_u64(exact), x.exponent() / 2)?;
                return Ok(Ball::from_dyadic(root));
            }
        }
        if precision >= WIDE_POINT_BITS {
            return reciprocal_short_root(word, x.exponent(), precision, run);
        }
        enclose_shifted(word, shift as u64, width, run)?
    } else if shift >= 0 {
        dense_midpoint(&x.mantissa().shift_left(shift as u64), exact, run)?
    } else {
        // A normalized dyadic has an odd mantissa, so this drops a bit.
        let (root, _) = dense_midpoint(
            &x.mantissa().shift_right_toward_zero((-shift) as u64),
            exact,
            run,
        )?;
        (root, 1)
    };
    super::fixed::to_ball(root, radius, exponent)
}

pub(super) fn positive_root(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    if precision < THRESHOLD {
        return super::intervals::root(x, precision, run);
    }
    positive_point_or_ball(x, precision, run)
}

fn positive_point_or_ball(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    root_input(x)?;
    if x.is_exact() {
        return point(x.midpoint(), precision, run);
    }
    let low = lower(x)?;
    if low.is_negative() {
        return Err(ArithmeticError::NotDetermined);
    }
    if low.is_zero() {
        return hull(&zero(), &point(&upper(x)?, precision, run)?);
    }
    let centre = point_on_grid(x.midpoint(), precision, false, run)?;
    // |sqrt(x)-sqrt(m)| <= r / (2 sqrt(low)). Use a short, downward
    // rounded radicand here so the derivative bound stays inexpensive.
    let short = low.round(32, Rounding::TowardNegativeInfinity)?.0;
    let twice = super::intervals::root_down(&short, run)?.multiply_by_power_of_two(1)?;
    let spread = super::intervals::quotient_up(x.radius(), &twice, run)?;
    widen(centre, &spread)
}

/// Directed square roots and quotient for a complex dyadic point on a
/// bounded grid. Form only the larger component from the modulus, then
/// use 2 Re(w) Im(w) = Im(z) for the smaller one, so neither subtraction
/// nor a rounded sign can change the principal root.
fn short_complex(a: &Ball, b: &Ball, run: &Run) -> Result<Option<Complex>> {
    const SCALE: i64 = 63;
    let on_grid = |value: &Ball| -> Option<u128> {
        if !value.is_exact() {
            return None;
        }
        let middle = value.midpoint();
        let word = u128::from(middle.mantissa().to_i64()?.unsigned_abs());
        let shift = middle.exponent().checked_add(SCALE)?;
        if !(0..64).contains(&shift) {
            return None;
        }
        Some(word << shift)
    };
    let (Some(x), Some(y)) = (on_grid(a), on_grid(b)) else {
        return Ok(None);
    };
    if y == 0 || x.max(y) < (1 << (SCALE - 2)) || x.max(y) > (1 << SCALE) + (1 << (SCALE - 1)) {
        return Ok(None);
    }
    run.check()?;
    // Each square fits on its own: x,y <= 3 * 2^62. If the sum
    // does not fit, fall back to the general root.
    let Some(square) = (x * x).checked_add(y * y) else {
        return Ok(None);
    };
    let norm = square.isqrt();
    let norm_upper = norm + u128::from(norm * norm != square);
    // The norm is at most 2^64 after the sum check. Adding x and
    // shifting by 62 fits in u128 and gives the squared component
    // at scale 126. The lower norm is at least 2^61, so lo > 0.
    let lo = ((norm + x) << (SCALE - 1)).isqrt();
    let upper_square = (norm_upper + x) << (SCALE - 1);
    // The norm grid introduces at most one unit, so the two squared
    // values differ by at most 2^62. Since norm >= 2^61, lo >= 2^61 and
    // consecutive squares above lo are separated by more than 2^62.
    // Thus ceil(sqrt(upper_square)) is at most lo+2: compare the two
    // candidate squares (which fit since upper_square < 2^127).
    let hi = if lo * lo == upper_square {
        lo
    } else if (lo + 1) * (lo + 1) >= upper_square {
        lo + 1
    } else {
        lo + 2
    };
    let numerator = y << (SCALE - 1);
    let small_lo = numerator / hi;
    let small_hi = numerator.div_ceil(lo);
    let interval = |lo: u128, hi: u128, negative: bool| {
        let sum = (lo + hi) as i128;
        use super::short_series::dyadic_from_stack;
        let center = dyadic_from_stack(if negative { -sum } else { sum }, -SCALE - 1)?;
        let radius = dyadic_from_stack((hi - lo) as i128, -SCALE - 1)?;
        Ball::new(center, &radius)
    };
    let negative_imaginary = b.midpoint().is_negative();
    Ok(Some(if a.midpoint().is_negative() {
        Complex {
            real: interval(small_lo, small_hi, false)?,
            imaginary: interval(lo, hi, negative_imaginary)?,
        }
    } else {
        Complex {
            real: interval(lo, hi, false)?,
            imaginary: interval(small_lo, small_hi, negative_imaginary)?,
        }
    }))
}

/// Principal root. On boxes touching the origin or straddling an axis, leave
/// the more detailed cut and continuity cases to the retained kernel.
pub(super) fn complex(z: &Complex, precision: u64, run: &Run) -> Result<Complex> {
    let retained = || super::square_root::square_root(z, precision, run);
    let (a, b) = (&z.real, &z.imaginary);
    if is_real(z) && a.is_exact() {
        root_input(a)?;
        let root = point(&a.midpoint().abs(), precision, run)?;
        return Ok(if a.midpoint().is_negative() {
            Complex {
                real: zero(),
                imaginary: root,
            }
        } else {
            Complex::real(root)
        });
    }
    if precision <= 61
        && let Some(result) = short_complex(a, b, run)?
    {
        return Ok(result);
    }
    // Away from the cut and at an exact short point, the norm square
    // stays exact up to the root. The second root gets a narrow input
    // and needs just one point evaluation plus a derivative bound.
    let short_point = a.is_exact()
        && b.is_exact()
        && a.midpoint().mantissa().bit_length() <= 32
        && b.midpoint().mantissa().bit_length() <= 32
        && a.midpoint().exponent().abs_diff(b.midpoint().exponent()) <= 32;
    if precision < THRESHOLD && !short_point {
        return retained();
    }
    root_input(a)?;
    root_input(b)?;
    if is_real(z) {
        if lower(a)?.signum() >= 0 {
            return Ok(Complex::real(positive_root(a, precision, run)?));
        }
        if upper(a)?.signum() <= 0 {
            return Ok(Complex {
                real: zero(),
                imaginary: positive_root(&a.negate(), precision, run)?,
            });
        }
        return retained();
    }
    let positive_real = positive(a)?;
    let upper_half = lower(b)?.signum() > 0;
    let lower_half = upper(b)?.signum() < 0;
    if !positive_real && !upper_half && !lower_half {
        return retained();
    }
    let precision = if short_point && precision < THRESHOLD {
        precision + 8
    } else {
        precision
    };
    let norm_square = if short_point {
        let a = a.midpoint();
        let b = b.midpoint();
        Ball::from_dyadic(a.multiply(a, run)?.add(&b.multiply(b, run)?)?)
    } else {
        square(a, precision, run)?.add(&square(b, precision, run)?, precision)?
    };
    let modulus = positive_point_or_ball(&norm_square, precision, run)?;
    if positive_real {
        let sum = scale(&modulus.add(a, precision)?, -1)?;
        let u = positive_point_or_ball(&sum, precision, run)?;
        let v = super::fast_quotient::divide_ball(b, &scale(&u, 1)?, precision, run)?;
        Ok(Complex {
            real: u,
            imaginary: v,
        })
    } else {
        let difference = scale(&modulus.subtract(a, precision)?, -1)?;
        let v = positive_point_or_ball(&difference, precision, run)?;
        let v = if upper_half { v } else { v.negate() };
        let u = super::fast_quotient::divide_ball(b, &scale(&v, 1)?, precision, run)?;
        Ok(Complex {
            real: u,
            imaginary: v,
        })
    }
}

fn lift_divide(n: &Integer, d: &Integer, run: &Run) -> Result<(Integer, Integer)> {
    // A short quotient is better served by Knuth's digit steps. For the
    // last large lifts, Newton reuses the wide product kernel instead.
    // At this crossover both operands are also in GMP's native division
    // range whenever the backend allows a product of the same sizes.
    let divisor_bits = d.bit_length();
    if divisor_bits < 8192 {
        return n.divide_floor(d, run);
    }
    let dividend_bits = n.bit_length();
    if dividend_bits >= divisor_bits + 8192
        && !Integer::prefers_native_product(
            divisor_bits.div_ceil(64) as usize,
            dividend_bits.div_ceil(64) as usize,
            run,
        )
    {
        super::fast_quotient::divide(n, d, run)
    } else {
        n.divide_floor(d, run)
    }
}
