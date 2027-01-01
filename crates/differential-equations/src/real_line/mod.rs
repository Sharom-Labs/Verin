//! Statements about the solutions of an equation on a real interval, from
//! exact facts about rational functions over `ℚ`: how far a solution
//! exists, whether it is the only one, and the eigenvalues of a regular
//! problem of Sturm and Liouville.
//!
//! No solution is computed here, and no float decides anything. Signs come
//! from [`IntegerPolynomial::real_root_count`] and values at rational
//! points; ranges are enclosures by rational numbers.

pub mod autonomous;
pub mod existence;
pub mod reading;
pub mod sturm_liouville;

pub use reading::{Existence, existence};

use verin_kernel::{Ctx, Error, Rational};
use verin_polynomials::{IntegerPolynomial, RationalPolynomial, RealInterval};

use crate::polynomial_error;

/// A rational function over `ℚ`, in lowest terms.
#[derive(Clone, Debug, PartialEq)]
pub struct RationalFunction {
    pub numerator: RationalPolynomial,
    pub denominator: RationalPolynomial,
}

/// `[lower, upper]` with `lower < upper`.
#[derive(Clone, Debug, PartialEq)]
pub struct Interval {
    pub lower: Rational,
    pub upper: Rational,
}

/// An end of an open interval of the real line.
#[derive(Clone, Debug, PartialEq)]
pub enum End {
    Infinite,
    /// The root of `polynomial` in `location`.
    Root {
        polynomial: IntegerPolynomial,
        location: RealInterval,
    },
}

impl RationalFunction {
    pub fn polynomial(p: RationalPolynomial) -> Self {
        RationalFunction {
            numerator: p,
            denominator: RationalPolynomial::constant(Rational::ONE),
        }
    }

    pub fn constant(value: Rational) -> Self {
        Self::polynomial(RationalPolynomial::constant(value))
    }

    pub fn is_zero(&self) -> bool {
        self.numerator.is_zero()
    }

    /// The value when it is a constant.
    pub fn constant_value(&self, ctx: &Ctx<'_>) -> Result<Option<Rational>, Error> {
        if self.numerator.degree().unwrap_or(0) > 0 || self.denominator.degree() != Some(0) {
            return Ok(None);
        }
        let value = self
            .numerator
            .coefficient(0)
            .divide(&self.denominator.coefficient(0), ctx.run())?;
        Ok(Some(value))
    }

    /// The sign it has on all of `on`, or `None` when it has a pole or a
    /// zero there or is zero.
    pub fn sign_on(&self, ctx: &Ctx<'_>, on: &Interval) -> Result<Option<i32>, Error> {
        let above = sign_on(ctx, &self.numerator, on)?;
        let below = sign_on(ctx, &self.denominator, on)?;
        Ok(match (above, below) {
            (Some(above), Some(below)) => Some(above * below),
            _ => None,
        })
    }

    /// Rational bounds of its values on `on`, or `None` when the
    /// denominator is not bounded away from zero by the enclosure.
    pub fn range_on(&self, ctx: &Ctx<'_>, on: &Interval) -> Result<Option<Interval>, Error> {
        let run = ctx.run();
        let pieces = Rational::from_i128_ratio(1, PIECES)?;
        let width = on.upper.subtract(&on.lower, run)?.multiply(&pieces, run)?;
        let half = width.multiply(&Rational::from_i128_ratio(1, 2)?, run)?;
        let mut middle = on.lower.add(&half, run)?;
        let mut whole: Option<Interval> = None;
        for _ in 0..PIECES {
            ctx.check()?;
            let above = polynomial_range(ctx, &self.numerator, &middle, &half)?;
            let below = polynomial_range(ctx, &self.denominator, &middle, &half)?;
            if below.lower.signum() <= 0 && below.upper.signum() >= 0 {
                return Ok(None);
            }
            for a in [&above.lower, &above.upper] {
                for b in [&below.lower, &below.upper] {
                    let value = a.divide(b, run)?;
                    whole = Some(match whole {
                        None => Interval {
                            lower: value.clone(),
                            upper: value,
                        },
                        Some(known) => Interval {
                            lower: known.lower.min(value.clone()),
                            upper: known.upper.max(value),
                        },
                    });
                }
            }
            middle = middle.add(&width, run)?;
        }
        Ok(whole)
    }
}

/// How many parts of an interval are enclosed one by one.
const PIECES: i128 = 32;

/// `p(m + h)` for `|h| ≤ half`, by the Taylor coefficients at `m`.
fn polynomial_range(
    ctx: &Ctx<'_>,
    p: &RationalPolynomial,
    middle: &Rational,
    half: &Rational,
) -> Result<Interval, Error> {
    let run = ctx.run();
    let mut c = p.coefficients().to_vec();
    for start in 0..c.len().saturating_sub(1) {
        ctx.check()?;
        for index in (start..c.len() - 1).rev() {
            c[index] = c[index].add(&c[index + 1].multiply(middle, run)?, run)?;
        }
    }
    let center = c.first().cloned().unwrap_or(Rational::ZERO);
    let (mut reach, mut power) = (Rational::ZERO, Rational::ONE);
    for value in c.iter().skip(1) {
        power = power.multiply(half, run)?;
        reach = reach.add(&value.abs().multiply(&power, run)?, run)?;
    }
    Ok(Interval {
        lower: center.subtract(&reach, run)?,
        upper: center.add(&reach, run)?,
    })
}

/// The integer polynomial with the same roots and the same signs.
fn primitive(ctx: &Ctx<'_>, p: &RationalPolynomial) -> Result<IntegerPolynomial, Error> {
    Ok(p.content_and_primitive_part(ctx.run())
        .map_err(polynomial_error)?
        .1)
}

/// The sign `p` has on all of the closed interval, or `None`.
fn sign_on(ctx: &Ctx<'_>, p: &RationalPolynomial, on: &Interval) -> Result<Option<i32>, Error> {
    if p.is_zero() {
        return Ok(None);
    }
    let run = ctx.run();
    let p = primitive(ctx, p)?;
    let sign = p.sign_at(&on.lower, run).map_err(polynomial_error)?;
    // `None` also says that an end is a root.
    let count = p
        .real_root_count(Some(&on.lower), Some(&on.upper), run)
        .map_err(polynomial_error)?;
    Ok((count == Some(0) && sign != 0).then_some(sign))
}

/// The real roots next to `at` on the left and on the right of a nonzero
/// `p`, or `None` when `at` is a root.
pub(crate) fn neighbors(
    ctx: &Ctx<'_>,
    p: &RationalPolynomial,
    at: &Rational,
) -> Result<Option<[End; 2]>, Error> {
    let run = ctx.run();
    let p = primitive(ctx, p)?
        .square_free_part(run)
        .map_err(polynomial_error)?;
    if p.sign_at(at, run).map_err(polynomial_error)? == 0 {
        return Ok(None);
    }
    let mut ends = [End::Infinite, End::Infinite];
    for location in p.isolate_real_roots(run).map_err(polynomial_error)? {
        // Whether the root is on the left of `at`.
        let is_left = if location.upper <= *at {
            true
        } else if location.lower >= *at {
            false
        } else {
            // `at` is inside: the root is where the sign changes.
            let first = p.sign_at(&location.lower, run).map_err(polynomial_error)?;
            p.sign_at(at, run).map_err(polynomial_error)? != first
        };
        let end = End::Root {
            polynomial: p.clone(),
            location,
        };
        // The roots come in ascending order.
        if is_left {
            ends[0] = end;
        } else {
            ends[1] = end;
            break;
        }
    }
    Ok(Some(ends))
}
