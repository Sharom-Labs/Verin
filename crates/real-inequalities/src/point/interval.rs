//! Closed intervals with rational ends, and simple rational numbers in gaps.

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;
use verin_polynomials::PolynomialError;

use super::Coordinate;

/// The closed interval from `lower` to `upper`.
#[derive(Clone, Debug)]
pub(crate) struct Interval {
    pub(crate) lower: Rational,
    pub(crate) upper: Rational,
}

impl Interval {
    pub(crate) fn exact(value: Rational) -> Interval {
        Interval {
            lower: value.clone(),
            upper: value,
        }
    }

    pub(crate) fn add(&self, other: &Interval, run: &Run) -> Result<Interval, PolynomialError> {
        Ok(Interval {
            lower: self.lower.add(&other.lower, run)?,
            upper: self.upper.add(&other.upper, run)?,
        })
    }

    pub(crate) fn multiply(
        &self,
        other: &Interval,
        run: &Run,
    ) -> Result<Interval, PolynomialError> {
        let products = [
            self.lower.multiply(&other.lower, run)?,
            self.lower.multiply(&other.upper, run)?,
            self.upper.multiply(&other.lower, run)?,
            self.upper.multiply(&other.upper, run)?,
        ];
        let mut lower = products[0].clone();
        let mut upper = products[0].clone();
        for product in &products[1..] {
            if *product < lower {
                lower = product.clone();
            }
            if *product > upper {
                upper = product.clone();
            }
        }
        Ok(Interval { lower, upper })
    }

    /// The set of powers, tight also for even exponents around zero.
    pub(crate) fn power(&self, exponent: u32, run: &Run) -> Result<Interval, PolynomialError> {
        let low = self.lower.power(i64::from(exponent), run)?;
        let high = self.upper.power(i64::from(exponent), run)?;
        if exponent % 2 == 1 || self.lower.signum() >= 0 {
            return Ok(Interval {
                lower: low,
                upper: high,
            });
        }
        if self.upper.signum() <= 0 {
            return Ok(Interval {
                lower: high,
                upper: low,
            });
        }
        Ok(Interval {
            lower: Rational::ZERO,
            upper: low.max(high),
        })
    }

    /// The common sign of all members, if they have one.
    pub(crate) fn sign(&self) -> Option<i32> {
        let (low, high) = (self.lower.signum(), self.upper.signum());
        (low == high).then_some(low)
    }

    /// The largest absolute value of a member.
    pub(crate) fn magnitude(&self) -> Rational {
        self.lower.abs().max(self.upper.abs())
    }
}

fn floor(value: &Rational, run: &Run) -> Result<Integer, PolynomialError> {
    Ok(value.numerator().divide_floor(value.denominator(), run)?.0)
}

/// An integer below `value`.
fn below(value: &Rational, run: &Run) -> Result<Rational, PolynomialError> {
    Ok(Rational::from_integer(
        floor(value, run)?.subtract(&Integer::ONE),
    ))
}

/// An integer above `value`.
fn above(value: &Rational, run: &Run) -> Result<Rational, PolynomialError> {
    Ok(Rational::from_integer(
        floor(value, run)?.add(&Integer::ONE),
    ))
}

/// The rational number of smallest denominator strictly between `lower` and
/// `upper`, by continued fractions. Requires `lower < upper`.
fn between(lower: &Rational, upper: &Rational, run: &Run) -> Result<Rational, PolynomialError> {
    if lower.signum() < 0 && upper.signum() > 0 {
        return Ok(Rational::ZERO);
    }
    if upper.signum() <= 0 {
        return Ok(between(&upper.negate(), &lower.negate(), run)?.negate());
    }
    // 0 <= lower < upper. Peel off integer parts until an integer fits; `None`
    // is infinity, which the reciprocal of zero gives.
    let mut low = lower.clone();
    let mut high = Some(upper.clone());
    let mut parts = Vec::new();
    let mut value = loop {
        run.check()?;
        let part = floor(&low, run)?;
        let next = Rational::from_integer(part.add(&Integer::ONE));
        let fits = match &high {
            None => true,
            Some(high) => next < *high,
        };
        let Some(bound) = high.as_ref().filter(|_| !fits) else {
            break next;
        };
        // part <= low < high <= part + 1, so the wanted number is part + 1/t.
        let whole = Rational::from_integer(part);
        let new_low = bound.subtract(&whole, run)?.reciprocal()?;
        let rest = low.subtract(&whole, run)?;
        high = if rest.is_zero() {
            None
        } else {
            Some(rest.reciprocal()?)
        };
        low = new_low;
        parts.push(whole);
    };
    while let Some(part) = parts.pop() {
        value = part.add(&value.reciprocal()?, run)?;
    }
    Ok(value)
}

/// A simple rational number strictly between two coordinates, where `None`
/// is an infinite end. `Point::compare` has told the two apart.
pub(crate) fn gap(
    lower: Option<&Coordinate>,
    upper: Option<&Coordinate>,
    run: &Run,
) -> Result<Rational, PolynomialError> {
    match (lower, upper) {
        (None, None) => Ok(Rational::ZERO),
        (None, Some(upper)) => below(upper.bounds().0, run),
        (Some(lower), None) => above(lower.bounds().1, run),
        (Some(lower), Some(upper)) => {
            let (low, high) = (lower.bounds().1, upper.bounds().0);
            if low < high {
                between(low, high, run)
            } else {
                // Two open intervals that share an end, which is no root.
                Ok(low.clone())
            }
        }
    }
}
