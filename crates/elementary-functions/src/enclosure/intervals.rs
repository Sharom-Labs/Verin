//! Interval views of balls (exact ends and signs), upward-rounded bounds for
//! widening results, and the error settling shared by the enclosures of the
//! inverse and hyperbolic functions.

use cedar_arithmetic::{ArithmeticError, Ball, Dyadic, Rounding};
use cedar_execution::Run;
use cedar_kernel::{Error, ErrorKind};

use super::complex::Complex;

pub(crate) type Result<T> = std::result::Result<T, ArithmeticError>;

/// Significant bits of the bounds that widen results.
const BOUND_BITS: u64 = 30;

/// Refuse an out-of-workspace exact alignment before allocating its limbs.
/// Intermediate boxes (unlike the inputs) need not have passed the hook checks.
fn within(d: &Dyadic, size: i64) -> Result<()> {
    let e = d.exponent();
    if e < -size || e > size || e + d.mantissa().bit_length() as i64 > size {
        return Err(ArithmeticError::NotDetermined);
    }
    Ok(())
}

pub(super) fn check(x: &Ball) -> Result<()> {
    within(x.midpoint(), 4194304)?;
    within(x.radius(), 4194304)
}

/// Near the origin the complex square root aligns *squares* of endpoints.
pub(super) fn root_input(x: &Ball) -> Result<()> {
    within(x.midpoint(), 3145728)?;
    within(x.radius(), 3145728)
}

pub(super) fn hull(low: &Ball, high: &Ball) -> Result<Ball> {
    check(low)?;
    check(high)?;
    super::balls::hull(low, high)
}

pub(super) fn log_positive(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    within(x.midpoint(), 1048576)?;
    within(x.radius(), 1048576)?;
    super::logarithm::logarithm(x, precision, run)
}

/// The lower end of the ball, exactly.
pub(crate) fn lower(x: &Ball) -> Result<Dyadic> {
    x.midpoint().subtract(x.radius())
}

/// The upper end of the ball, exactly.
pub(crate) fn upper(x: &Ball) -> Result<Dyadic> {
    x.midpoint().add(x.radius())
}

/// The largest `|x|` over the ball, exactly.
pub(crate) fn magnitude(x: &Ball) -> Result<Dyadic> {
    x.midpoint().abs().add(x.radius())
}

/// Every point of the ball is above zero.
pub(crate) fn positive(x: &Ball) -> Result<bool> {
    Ok(lower(x)?.signum() > 0)
}

/// Every point of the ball is below zero.
pub(crate) fn negative(x: &Ball) -> Result<bool> {
    Ok(upper(x)?.signum() < 0)
}

/// Every point of the ball is at or above zero.
pub(crate) fn nonnegative(x: &Ball) -> Result<bool> {
    Ok(lower(x)?.signum() >= 0)
}

/// The ball is the single point zero.
pub(crate) fn is_zero(x: &Ball) -> bool {
    x.is_exact() && x.midpoint().is_zero()
}

/// The box is real: its imaginary part is exactly zero.
pub(crate) fn is_real(z: &Complex) -> bool {
    is_zero(&z.imaginary)
}

/// The ball is the single point `value`.
pub(crate) fn is_exactly(x: &Ball, value: i64) -> bool {
    x.is_exact()
        && *x.midpoint() == Dyadic::from_integer(&cedar_arithmetic::Integer::from_i64(value))
}

/// The points of `x` at or above zero, for a quantity known to be
/// nonnegative (the rest of the ball is overestimation).
pub(crate) fn clamp_nonnegative(x: Ball) -> Result<Ball> {
    check(&x)?;
    if nonnegative(&x)? {
        return Ok(x);
    }
    let high = upper(&x)?;
    if high.is_negative() {
        return Err(ArithmeticError::NotDetermined);
    }
    let half = high.multiply_by_power_of_two(-1)?;
    Ball::new(half.clone(), &half)
}

/// `x²`, as a ball of nonnegative numbers.
pub(crate) fn square(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    clamp_nonnegative(x.multiply(x, precision, run)?)
}

/// `√x` for a quantity known to be nonnegative: a ball reaching below zero
/// cannot be decided (never an undefined square root).
pub(crate) fn root(x: &Ball, precision: u64, run: &Run) -> Result<Ball> {
    check(x)?;
    match x.square_root(precision, run) {
        Err(ArithmeticError::SquareRootOfNegative) => Err(ArithmeticError::NotDetermined),
        other => other,
    }
}

/// `i z`, exactly.
pub(crate) fn times_i(z: &Complex) -> Complex {
    Complex {
        real: z.imaginary.negate(),
        imaginary: z.real.clone(),
    }
}

/// `-i z`, exactly.
pub(crate) fn times_minus_i(z: &Complex) -> Complex {
    Complex {
        real: z.imaginary.clone(),
        imaginary: z.real.negate(),
    }
}

/// `a b`, rounded up (for nonnegative `a`, `b`).
pub(crate) fn product_up(a: &Dyadic, b: &Dyadic, run: &Run) -> Result<Dyadic> {
    Ok(
        a.multiply_rounded(b, BOUND_BITS, Rounding::TowardPositiveInfinity, run)?
            .0,
    )
}

/// `a b`, rounded down (for nonnegative `a`, `b`).
pub(crate) fn product_down(a: &Dyadic, b: &Dyadic, run: &Run) -> Result<Dyadic> {
    Ok(
        a.multiply_rounded(b, BOUND_BITS, Rounding::TowardNegativeInfinity, run)?
            .0,
    )
}

/// `a / b`, rounded up (for nonnegative `a` and positive `b`).
pub(crate) fn quotient_up(a: &Dyadic, b: &Dyadic, run: &Run) -> Result<Dyadic> {
    if b.signum() <= 0 {
        return Err(ArithmeticError::NotDetermined);
    }
    Ok(
        a.divide_rounded(b, BOUND_BITS, Rounding::TowardPositiveInfinity, run)?
            .0,
    )
}

/// `√a`, rounded down (for nonnegative `a`).
pub(crate) fn root_down(a: &Dyadic, run: &Run) -> Result<Dyadic> {
    Ok(
        a.square_root_rounded(BOUND_BITS, Rounding::TowardNegativeInfinity, run)?
            .0,
    )
}

/// `a + b`, rounded down.
pub(crate) fn sum_down(a: &Dyadic, b: &Dyadic) -> Result<Dyadic> {
    Ok(
        a.add_rounded(b, BOUND_BITS, Rounding::TowardNegativeInfinity)?
            .0,
    )
}

/// `center` widened by `radius · slope` (rounded up): the function at
/// every point of a ball of this radius around the center's argument, for
/// `slope` bounding the derivative's size over the ball.
pub(crate) fn spread(center: Ball, radius: &Dyadic, slope: &Dyadic, run: &Run) -> Result<Ball> {
    if radius.is_zero() {
        return Ok(center);
    }
    let width = product_up(radius, slope, run)?;
    grow(center, &width)
}

/// `center` widened by `radius / denominator` (rounded up), for a positive
/// lower bound `denominator` of `1 / |f'|` over the ball.
pub(crate) fn spread_over(
    center: Ball,
    radius: &Dyadic,
    denominator: &Dyadic,
    run: &Run,
) -> Result<Ball> {
    if radius.is_zero() {
        return Ok(center);
    }
    let width = quotient_up(radius, denominator, run)?;
    grow(center, &width)
}

fn grow(center: Ball, width: &Dyadic) -> Result<Ball> {
    within(center.radius(), 4194304)?;
    within(width, 4194304)?;
    let grown = center.radius().add(width)?;
    Ball::new(center.midpoint().clone(), &grown)
}

/// The kernel error for an internal computation whose definedness was
/// already settled: a division by an exact zero or a square root of a
/// negative ball there only means the boxes were too wide to decide.
pub(crate) fn settle<T>(result: std::result::Result<T, Error>) -> std::result::Result<T, Error> {
    match result {
        Err(Error {
            kind: ErrorKind::Undefined { .. },
            ..
        }) => Err(Error::from(ArithmeticError::NotDetermined)),
        other => other,
    }
}

/// `Undefined`, for a function undefined at every point of its boxes.
pub(crate) fn undefined(message: &str) -> Error {
    Error::new(ErrorKind::Undefined { condition: None }, message)
}
