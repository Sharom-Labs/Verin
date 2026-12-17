//! Real enclosures: argument reduction, then a Taylor (or `atanh`) series
//! evaluated in ball arithmetic, plus a rigorous bound on the omitted tail.
//!
//! Evaluating a polynomial in ball arithmetic on a ball encloses its values
//! at every point of the ball; the tail bounds hold uniformly over the ball
//! (they use an upper bound of `|x|`). So every result encloses the
//! function's values at every point of the input ball. Simple, not fast:
//! no caching of `π` or `log 2`, no binary splitting.

use cedar_arithmetic::{ArithmeticError, Ball, Dyadic, Integer};
use cedar_execution::Run;

type Result<T> = std::result::Result<T, ArithmeticError>;

/// Extra working bits on top of the requested precision.
const GUARD: u64 = 24;

pub(crate) fn exact(value: Dyadic) -> Ball {
    Ball::from_dyadic(value)
}

pub(crate) fn one() -> Ball {
    exact(Dyadic::ONE)
}

pub(crate) fn integer(value: i64) -> Ball {
    exact(Dyadic::from_integer(&Integer::from_i64(value)))
}

/// `x · 2^shift`, exactly.
pub(crate) fn scale(x: &Ball, shift: i64) -> Result<Ball> {
    Ball::new(
        x.midpoint().multiply_by_power_of_two(shift)?,
        &x.radius().multiply_by_power_of_two(shift)?,
    )
}

/// An upper bound of `|x|` over the ball.
fn magnitude(x: &Ball) -> Result<Dyadic> {
    x.midpoint().abs().add(x.radius())
}

/// `e` with `|d| < 2^e`; very negative for zero.
fn top(d: &Dyadic) -> i64 {
    if d.is_zero() {
        -(1 << 40)
    } else {
        d.exponent() + d.mantissa().bit_length() as i64
    }
}

/// `x` widened by `error` on both sides.
fn widen(x: &Ball, error: Dyadic, precision: u64) -> Result<Ball> {
    x.add(&Ball::new(Dyadic::ZERO, &error)?, precision)
}

fn reciprocal(n: i64, precision: u64, run: &Run) -> Result<Ball> {
    one().divide(&integer(n), precision, run)
}

/// Bits needed for `|value|`.
fn bits(value: i64) -> u64 {
    u64::from(64 - value.unsigned_abs().leading_zeros())
}

/// `exp x`: `x = 2^s r` with `|r| < 2^-8`, Taylor series for `exp r`, then
/// `s` squarings (each doubles the relative error, so `s` guard bits).
pub(crate) fn exponential(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    if x.is_exact() && x.midpoint().is_zero() {
        return Ok(one());
    }
    let size = top(&magnitude(x)?);
    if size > 62 {
        return Err(ArithmeticError::NotDetermined);
    }
    let squarings = (size + 8).max(0);
    let working = precision + squarings as u64 + GUARD;
    let reduced = scale(x, -squarings)?;
    // |r| < 2^reduced_size <= 2^-8.
    let reduced_size = top(&magnitude(&reduced)?).min(-8);
    // Degree n with |remainder| <= e^|r| |r|^(n+1) / (n+1)! < 2^(1 + reduced_size (n+1)).
    let degree = (working as i64 + 4) / -reduced_size + 1;
    let mut sum = one();
    for k in (1..=degree).rev() {
        run.check()?;
        let term = reduced
            .multiply(&sum, working, run)?
            .divide(&integer(k), working, run)?;
        sum = one().add(&term, working)?;
    }
    let tail = Dyadic::power_of_two(1 + reduced_size * (degree + 1));
    sum = widen(&sum, tail, working)?;
    for _ in 0..squarings {
        run.check()?;
        sum = sum.multiply(&sum, working, run)?;
    }
    Ok(sum)
}

/// `2 atanh z = 2 Σ z^(2j+1)/(2j+1)` for `|z| < 1/2`; the tail after `n`
/// terms is at most `|z|^(2n+1) / (1 - z²) < 2 |z|^(2n+1)`, doubled.
fn twice_inverse_hyperbolic_tangent(z: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    let size = top(&magnitude(z)?);
    if size > -1 {
        return Err(ArithmeticError::NotDetermined);
    }
    let terms = ((precision as i64 + 4) / -size + 1) / 2 + 1;
    let square = z.multiply(z, precision, run)?;
    let mut sum = reciprocal(2 * terms - 1, precision, run)?;
    for j in (0..terms - 1).rev() {
        run.check()?;
        let term = square.multiply(&sum, precision, run)?;
        sum = reciprocal(2 * j + 1, precision, run)?.add(&term, precision)?;
    }
    let sum = z.multiply(&sum, precision, run)?;
    let tail = Dyadic::power_of_two(1 + size * (2 * terms + 1));
    scale(&widen(&sum, tail, precision)?, 1)
}

/// `log 2 = 2 atanh(1/3)`.
fn logarithm_of_two(precision: u64, run: &Run) -> Result<Ball> {
    let third = one().divide(&integer(3), precision, run)?;
    twice_inverse_hyperbolic_tangent(&third, precision, run)
}

/// `log x` for a ball of positive reals: `x = 2^k y` with `y` in
/// `[3/4, 3/2)`, then `log y = 2 atanh((y - 1)/(y + 1))` (so `|z| <= 1/5`).
pub(crate) fn logarithm(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    if x.compare(&Ball::from_dyadic(Dyadic::ZERO)) != Some(std::cmp::Ordering::Greater) {
        return Err(ArithmeticError::NotDetermined);
    }
    if *x == one() {
        return Ok(exact(Dyadic::ZERO));
    }
    let mut k = top(x.midpoint());
    let mut y = scale(x, -k)?;
    let three_quarters = exact(Dyadic::from_parts(Integer::from_i64(3), -2)?);
    if exact(y.midpoint().clone()).compare(&three_quarters) == Some(std::cmp::Ordering::Less) {
        y = scale(&y, 1)?;
        k -= 1;
    }
    let working = precision + GUARD + bits(k);
    let z = y
        .subtract(&one(), working)?
        .divide(&y.add(&one(), working)?, working, run)?;
    let logarithm = twice_inverse_hyperbolic_tangent(&z, working, run)?;
    if k == 0 {
        return Ok(logarithm);
    }
    let two = logarithm_of_two(working, run)?;
    logarithm.add(&two.multiply(&integer(k), working, run)?, working)
}

/// `atan(1/k) = Σ (-1)^j / ((2j+1) k^(2j+1))`; alternating with decreasing
/// terms, so the tail is below the first omitted term, `k^-(2n+1)`.
fn inverse_tangent_of_reciprocal(k: i64, precision: u64, run: &Run) -> Result<Ball> {
    let per_factor = 63 - i64::from(k.unsigned_abs().leading_zeros());
    let terms = ((precision as i64 + 4) / per_factor + 1) / 2 + 1;
    let inverse_square = one().divide(&integer(k * k), precision, run)?;
    let mut sum = reciprocal(2 * terms - 1, precision, run)?;
    for j in (0..terms - 1).rev() {
        run.check()?;
        let term = inverse_square.multiply(&sum, precision, run)?;
        sum = reciprocal(2 * j + 1, precision, run)?.subtract(&term, precision)?;
    }
    let sum = sum.divide(&integer(k), precision, run)?;
    widen(
        &sum,
        Dyadic::power_of_two(-per_factor * (2 * terms + 1)),
        precision,
    )
}

/// `π = 16 atan(1/5) - 4 atan(1/239)` (Machin).
pub(crate) fn pi(precision: u64, run: &Run) -> Result<Ball> {
    let working = precision + GUARD;
    let fifth = inverse_tangent_of_reciprocal(5, working, run)?;
    let small = inverse_tangent_of_reciprocal(239, working, run)?;
    scale(&fifth, 4)?.subtract(&scale(&small, 2)?, working)
}

/// `atan t`: halve the angle with `atan t = 2 atan(t / (1 + √(1 + t²)))`
/// until `|t| < 2^-4`, then the alternating series (tail below `|t|^(2n+1)`).
pub(crate) fn inverse_tangent(t: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    let working = precision + GUARD;
    let mut reduced = t.clone();
    let mut doublings = 0;
    while top(&magnitude(&reduced)?) > -4 {
        if doublings > 64 {
            return Err(ArithmeticError::NotDetermined);
        }
        run.check()?;
        let square = reduced.multiply(&reduced, working, run)?;
        let root = one().add(&square, working)?.square_root(working, run)?;
        reduced = reduced.divide(&one().add(&root, working)?, working, run)?;
        doublings += 1;
    }
    let size = top(&magnitude(&reduced)?);
    let terms = ((working as i64 + 4) / -size + 1) / 2 + 1;
    let square = reduced.multiply(&reduced, working, run)?;
    let mut sum = reciprocal(2 * terms - 1, working, run)?;
    for j in (0..terms - 1).rev() {
        run.check()?;
        let term = square.multiply(&sum, working, run)?;
        sum = reciprocal(2 * j + 1, working, run)?.subtract(&term, working)?;
    }
    let sum = reduced.multiply(&sum, working, run)?;
    let sum = widen(&sum, Dyadic::power_of_two(size * (2 * terms + 1)), working)?;
    scale(&sum, doublings)
}

/// The nearest integer to a dyadic rational (ties away from zero suffice).
fn nearest(value: &Dyadic, run: &Run) -> Result<Integer> {
    let rational = value.to_rational();
    let twice = rational.numerator().add(rational.numerator());
    let shifted = twice.add(rational.denominator());
    let (quotient, _) =
        shifted.divide_floor(&rational.denominator().add(rational.denominator()), run)?;
    Ok(quotient)
}

/// `(sin x, cos x)`: `x = n π/2 + r` with `n` the nearest integer to the
/// midpoint over `π/2`, then Taylor series for `sin r`, `cos r` with the
/// Lagrange bound `|r|^K / K!`, then the quadrant `n mod 4`.
pub(crate) fn sine_cosine(x: &Ball, precision: u64, run: &Run) -> Result<(Ball, Ball)> {
    if x.is_exact() && x.midpoint().is_zero() {
        return Ok((exact(Dyadic::ZERO), one()));
    }
    let size = top(&magnitude(x)?).max(0);
    if size > 62 {
        return Err(ArithmeticError::NotDetermined);
    }
    let working = precision + size as u64 + GUARD;
    let half_pi = scale(&pi(working + size as u64, run)?, -1)?;
    let ratio = exact(x.midpoint().clone()).divide(&half_pi, 64 + size as u64, run)?;
    let quadrant = nearest(ratio.midpoint(), run)?;
    let shift = half_pi.multiply(&exact(Dyadic::from_integer(&quadrant)), working, run)?;
    let reduced = x.subtract(&shift, working)?;
    let (sine, cosine) = taylor_sine_cosine(&reduced, working, run)?;
    let (_, turn) = quadrant.divide_floor(&Integer::from_i64(4), run)?;
    Ok(match turn.to_i64() {
        Some(0) => (sine, cosine),
        Some(1) => (cosine, sine.negate()),
        Some(2) => (sine.negate(), cosine.negate()),
        _ => (cosine.negate(), sine),
    })
}

fn taylor_sine_cosine(r: &Ball, precision: u64, run: &Run) -> Result<(Ball, Ball)> {
    let bound = magnitude(r)?;
    // The smallest K with |r|^K / K! < 2^-(precision + 4), as a rigorous
    // upper bound computed in ball arithmetic.
    let limit = exact(Dyadic::power_of_two(-(precision as i64) - 4));
    let mut term = one();
    let mut order: i64 = 0;
    loop {
        run.check()?;
        order += 1;
        term = term
            .multiply(&exact(bound.clone()), 64, run)?
            .divide(&integer(order), 64, run)?;
        let upper = exact(magnitude(&term)?);
        if order >= 2 && upper.compare(&limit) == Some(std::cmp::Ordering::Less) {
            break;
        }
        if order > 100_000 {
            return Err(ArithmeticError::NotDetermined);
        }
    }
    let tail = magnitude(&term)?;
    let square = r.multiply(r, precision, run)?;
    // sin r = r (1 - r²/(2·3) (1 - r²/(4·5) (...))), odd degrees below K.
    let mut sine = one();
    for j in (1..=(order - 2) / 2).rev() {
        run.check()?;
        let factor = square.divide(&integer(2 * j * (2 * j + 1)), precision, run)?;
        sine = one().subtract(&factor.multiply(&sine, precision, run)?, precision)?;
    }
    let sine = widen(&r.multiply(&sine, precision, run)?, tail.clone(), precision)?;
    // cos r = 1 - r²/(1·2) (1 - r²/(3·4) (...)), even degrees below K.
    let mut cosine = one();
    for j in (1..=(order - 1) / 2).rev() {
        run.check()?;
        let factor = square.divide(&integer((2 * j - 1) * (2 * j)), precision, run)?;
        cosine = one().subtract(&factor.multiply(&cosine, precision, run)?, precision)?;
    }
    let cosine = widen(&cosine, tail, precision)?;
    Ok((sine, cosine))
}
