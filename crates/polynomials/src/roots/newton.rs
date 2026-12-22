//! Refinement by Newton's method, checked afterwards: the iterates are
//! rounded to dyadic numbers of growing precision (doubling each step), and
//! the result is accepted only when a box (interval) of the target width
//! around the last iterate lies inside the given isolating one and holds a
//! root by an exact count (a sign change). The isolating region holds one
//! root, so that root is the one. Newton's convergence is never trusted:
//! when the check fails the caller bisects and tries again.

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;

use super::gaussian::Gaussian;
use super::{ComplexBox, RealInterval};
use crate::{IntegerPolynomial, PolynomialError};

/// Newton steps tried before giving up.
const STEPS: usize = 40;

/// A point `(real + imaginary i) / 2^precision` with integer parts.
pub(super) struct Point {
    pub(super) real: Integer,
    pub(super) imaginary: Integer,
    pub(super) precision: u64,
}

impl Point {
    fn from_rationals(
        real: &Rational,
        imaginary: &Rational,
        precision: u64,
        run: &Run,
    ) -> Result<Point, PolynomialError> {
        Ok(Point {
            real: nearest(real, precision, run)?,
            imaginary: nearest(imaginary, precision, run)?,
            precision,
        })
    }

    fn to_gaussian(&self, run: &Run) -> Result<Gaussian, PolynomialError> {
        let denominator = Integer::ONE.shift_left(self.precision);
        Ok(Gaussian::new(
            Rational::new(self.real.clone(), denominator.clone(), run)?,
            Rational::new(self.imaginary.clone(), denominator, run)?,
        ))
    }
}

/// The integer nearest to `value · 2^bits`.
fn nearest(value: &Rational, bits: u64, run: &Run) -> Result<Integer, PolynomialError> {
    let scaled = value
        .numerator()
        .shift_left(bits + 1)
        .add(value.denominator());
    Ok(scaled
        .divide_floor(&value.denominator().shift_left(1), run)?
        .0)
}

/// `round(numerator / denominator)` for a positive denominator.
fn rounded_quotient(
    numerator: &Integer,
    denominator: &Integer,
    run: &Run,
) -> Result<Integer, PolynomialError> {
    let doubled = numerator.shift_left(1).add(denominator);
    Ok(doubled.divide_floor(&denominator.shift_left(1), run)?.0)
}

fn power_of_two(bits: u64, run: &Run) -> Result<Rational, PolynomialError> {
    Ok(Rational::new(
        Integer::ONE,
        Integer::ONE.shift_left(bits),
        run,
    )?)
}

/// One Newton step at the point's precision, in Gaussian integers: with
/// `D = 2^precision` and `Z = D z`, `V = D^n p(z)` and `S = D^(n-1) p'(z)`
/// are the scaled polynomial `Σ c_j D^(n-j) Z^j` and its derivative in `Z`,
/// and `D z' = Z - V / S`. Returns the step `V / S` (rounded), or `None`
/// when the slope vanishes.
pub(super) fn step(
    polynomial: &IntegerPolynomial,
    point: &Point,
    run: &Run,
) -> Result<Option<(Integer, Integer)>, PolynomialError> {
    let coefficients = polynomial.coefficients();
    let degree = coefficients.len() - 1;
    let (x, y) = (&point.real, &point.imaginary);
    let (mut value_real, mut value_imaginary) = (Integer::ZERO, Integer::ZERO);
    let (mut slope_real, mut slope_imaginary) = (Integer::ZERO, Integer::ZERO);
    let mut index = coefficients.len();
    while index > 0 {
        index -= 1;
        run.check()?;
        // slope = slope · Z + value; value = value · Z + c_j D^(n-j).
        let next_slope_real = slope_real
            .multiply(x, run)?
            .subtract(&slope_imaginary.multiply(y, run)?)
            .add(&value_real);
        let next_slope_imaginary = slope_real
            .multiply(y, run)?
            .add(&slope_imaginary.multiply(x, run)?)
            .add(&value_imaginary);
        slope_real = next_slope_real;
        slope_imaginary = next_slope_imaginary;
        let coefficient = coefficients[index].shift_left(point.precision * (degree - index) as u64);
        let next_real = value_real
            .multiply(x, run)?
            .subtract(&value_imaginary.multiply(y, run)?)
            .add(&coefficient);
        let next_imaginary = value_real
            .multiply(y, run)?
            .add(&value_imaginary.multiply(x, run)?);
        value_real = next_real;
        value_imaginary = next_imaginary;
    }
    let norm = slope_real
        .multiply(&slope_real, run)?
        .add(&slope_imaginary.multiply(&slope_imaginary, run)?);
    if norm.is_zero() {
        return Ok(None);
    }
    // V · conj(S) / |S|^2
    let real = value_real
        .multiply(&slope_real, run)?
        .add(&value_imaginary.multiply(&slope_imaginary, run)?);
    let imaginary = value_imaginary
        .multiply(&slope_real, run)?
        .subtract(&value_real.multiply(&slope_imaginary, run)?);
    Ok(Some((
        rounded_quotient(&real, &norm, run)?,
        rounded_quotient(&imaginary, &norm, run)?,
    )))
}

/// The last Newton iterate from `start`, accurate to about `2^-bits`, or
/// `None` when the slope vanishes, the iterates leave the region, or they
/// do not settle.
fn iterate(
    polynomial: &IntegerPolynomial,
    start: &Gaussian,
    bits: u64,
    inside: impl Fn(&Gaussian) -> bool,
    run: &Run,
) -> Result<Option<Gaussian>, PolynomialError> {
    let target = bits + 8;
    let mut point = Point::from_rationals(&start.real, &start.imaginary, 24.min(target), run)?;
    for _ in 0..STEPS {
        run.check()?;
        let Some((real_step, imaginary_step)) = step(polynomial, &point, run)? else {
            return Ok(None);
        };
        point.real = point.real.subtract(&real_step);
        point.imaginary = point.imaginary.subtract(&imaginary_step);
        if !inside(&point.to_gaussian(run)?) {
            return Ok(None);
        }
        // The step, in units of 2^-precision, below 2^(precision - bits - 4).
        let settled_bits = point.precision.saturating_sub(bits + 4);
        let small = point.precision == target
            && real_step.bit_length() <= settled_bits
            && imaginary_step.bit_length() <= settled_bits;
        if small {
            return Ok(Some(point.to_gaussian(run)?));
        }
        let next_precision = (point.precision * 2).min(target);
        let shift = next_precision - point.precision;
        point = Point {
            real: point.real.shift_left(shift),
            imaginary: point.imaginary.shift_left(shift),
            precision: next_precision,
        };
    }
    Ok(None)
}

fn within(value: &Rational, lower: &Rational, upper: &Rational) -> bool {
    lower <= value && value <= upper
}

/// A box of width `2^-bits` holding the root isolated by `area`, or `None`.
pub(super) fn refine_complex(
    polynomial: &IntegerPolynomial,
    area: &ComplexBox,
    bits: u64,
    run: &Run,
) -> Result<Option<ComplexBox>, PolynomialError> {
    let two = Rational::from_integer(Integer::from_i64(2));
    let start = Gaussian::new(
        area.real_lower
            .add(&area.real_upper, run)?
            .divide(&two, run)?,
        area.imaginary_lower
            .add(&area.imaginary_upper, run)?
            .divide(&two, run)?,
    );
    let inside = |point: &Gaussian| {
        within(&point.real, &area.real_lower, &area.real_upper)
            && within(
                &point.imaginary,
                &area.imaginary_lower,
                &area.imaginary_upper,
            )
    };
    let Some(center) = iterate(polynomial, &start, bits, inside, run)? else {
        return Ok(None);
    };
    // Half-widths just under 2^-(bits+1), moved slightly if a side is
    // degenerate (a zero of the imaginary part at a corner).
    for shrink in [0i64, 1, 3] {
        let half_width = power_of_two(bits + 1, run)?.multiply(
            &Rational::new(Integer::from_i64(64 - shrink), Integer::from_i64(64), run)?,
            run,
        )?;
        let candidate = ComplexBox {
            real_lower: center.real.subtract(&half_width, run)?,
            real_upper: center.real.add(&half_width, run)?,
            imaginary_lower: center.imaginary.subtract(&half_width, run)?,
            imaginary_upper: center.imaginary.add(&half_width, run)?,
        };
        let contained = area.real_lower <= candidate.real_lower
            && candidate.real_upper <= area.real_upper
            && area.imaginary_lower <= candidate.imaginary_lower
            && candidate.imaginary_upper <= area.imaginary_upper;
        if !contained {
            return Ok(None);
        }
        match polynomial.complex_root_count(&candidate, run)? {
            Some(1) => return Ok(Some(candidate)),
            Some(_) => return Ok(None),
            None => continue,
        }
    }
    Ok(None)
}

/// An interval of width `2^-bits` holding the root isolated by `interval`
/// (open, with a sign change), or `None`.
pub(super) fn refine_real(
    polynomial: &IntegerPolynomial,
    interval: &RealInterval,
    bits: u64,
    run: &Run,
) -> Result<Option<RealInterval>, PolynomialError> {
    let two = Rational::from_integer(Integer::from_i64(2));
    let start = Gaussian::new(
        interval
            .lower
            .add(&interval.upper, run)?
            .divide(&two, run)?,
        Rational::ZERO,
    );
    let inside = |point: &Gaussian| within(&point.real, &interval.lower, &interval.upper);
    let Some(center) = iterate(polynomial, &start, bits, inside, run)? else {
        return Ok(None);
    };
    let half_width = power_of_two(bits + 1, run)?;
    let lower = center.real.subtract(&half_width, run)?;
    let upper = center.real.add(&half_width, run)?;
    if lower < interval.lower || interval.upper < upper {
        return Ok(None);
    }
    let low = polynomial.sign_at(&lower, run)?;
    let high = polynomial.sign_at(&upper, run)?;
    if low * high < 0 {
        return Ok(Some(RealInterval { lower, upper }));
    }
    Ok(None)
}
