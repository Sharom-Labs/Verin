//! Ball (midpoint-radius) arithmetic: every operation returns a ball that
//! contains every result of the operation on points of its input balls.
//!
//! Midpoints are rounded to the working precision; radii are kept to
//! [`RADIUS_PRECISION`] bits and always rounded outward (up), with the
//! midpoint's rounding error added. A result that a ball is too wide to
//! decide is an explicit [`ArithmeticError::NotDetermined`], never a junk
//! value.

mod arithmetic;
mod bounds;
mod functions;

use std::cmp::Ordering;

use verin_execution::Run;

use crate::dyadic::Scaled;
use crate::magnitude::is_equal;
use crate::{ArithmeticError, Dyadic, Integer, Rational, Rounding};

/// Significant bits kept in a radius.
pub(crate) const RADIUS_PRECISION: u64 = 30;

/// The closed interval `[midpoint - radius, midpoint + radius]`.
///
/// Invariant: the radius is nonnegative with at most [`RADIUS_PRECISION`]
/// significant bits. Equality is equality as sets.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Ball {
    midpoint: Dyadic,
    radius: Dyadic,
}

impl Ball {
    /// The exact ball holding only `value`.
    pub fn from_dyadic(value: Dyadic) -> Ball {
        Ball {
            midpoint: value,
            radius: Dyadic::ZERO,
        }
    }

    /// A ball with this midpoint and a radius of at least `radius` (rounded
    /// up to the radius precision). A negative radius is an error.
    pub fn new(midpoint: Dyadic, radius: &Dyadic) -> Result<Ball, ArithmeticError> {
        if radius.is_negative() {
            return Err(ArithmeticError::NegativeRadius);
        }
        Ok(Ball {
            midpoint,
            radius: bounds::upper(radius)?,
        })
    }

    /// The integer, exact when it fits in `precision` bits and otherwise
    /// rounded to nearest with the exact rounding error as the radius
    /// (rounded up).
    pub fn from_integer(value: &Integer, precision: u64) -> Result<Ball, ArithmeticError> {
        let exact = Dyadic::from_integer(value);
        let (midpoint, direction) = exact.round(precision, Rounding::Nearest)?;
        if is_equal(direction) {
            return Ok(Ball::from_dyadic(midpoint));
        }
        let deviation = Scaled::of(&midpoint)
            .add(&Scaled::of(&exact).negate())
            .into_dyadic()?;
        Ok(Ball {
            midpoint,
            radius: bounds::upper(&deviation.abs())?,
        })
    }

    /// The rational rounded to nearest at `precision` bits, with the exact
    /// rounding error as the radius (rounded up). Cancellable.
    pub fn from_rational(
        value: &Rational,
        precision: u64,
        run: &Run,
    ) -> Result<Ball, ArithmeticError> {
        let (midpoint, direction) =
            Dyadic::from_rational(value, precision, Rounding::Nearest, run)?;
        if is_equal(direction) {
            return Ok(Ball::from_dyadic(midpoint));
        }
        let deviation = midpoint.to_rational().subtract(value, run)?.abs();
        let (radius, _) = Dyadic::from_rational(
            &deviation,
            RADIUS_PRECISION,
            Rounding::TowardPositiveInfinity,
            run,
        )?;
        Ok(Ball { midpoint, radius })
    }

    pub fn midpoint(&self) -> &Dyadic {
        &self.midpoint
    }

    /// Nonnegative.
    pub fn radius(&self) -> &Dyadic {
        &self.radius
    }

    /// Whether the ball is a single point (radius zero).
    pub fn is_exact(&self) -> bool {
        self.radius.is_zero()
    }

    /// The exact endpoints `(midpoint - radius, midpoint + radius)`: an
    /// interval guaranteed to contain every value the ball stands for.
    pub fn enclosure(&self) -> (Rational, Rational) {
        let midpoint = Scaled::of(&self.midpoint);
        let radius = Scaled::of(&self.radius);
        (
            midpoint.add(&radius.negate()).to_rational(),
            midpoint.add(&radius).to_rational(),
        )
    }

    /// Whether `value` lies in the ball (endpoints included).
    pub fn contains(&self, value: &Rational) -> bool {
        let (lower, upper) = self.enclosure();
        lower <= *value && *value <= upper
    }

    /// Whether zero lies in the ball.
    pub fn contains_zero(&self) -> bool {
        self.midpoint.abs() <= self.radius
    }

    /// Compares every point of `self` with every point of `other`: `Less`
    /// or `Greater` when all pairs agree, `Equal` only when both are the
    /// same single point, and `None` when the balls cannot decide.
    pub fn compare(&self, other: &Ball) -> Option<Ordering> {
        // The midpoints leave one answer, or none.
        match self.midpoint.cmp(&other.midpoint) {
            Ordering::Equal => (self.is_exact() && other.is_exact()).then_some(Ordering::Equal),
            Ordering::Greater => {
                (self.lower_end()? > other.upper_end()?).then_some(Ordering::Greater)
            }
            Ordering::Less => (self.upper_end()? < other.lower_end()?).then_some(Ordering::Less),
        }
    }

    /// The lower end, or a number just below it if its exact digits would
    /// fill the memory.
    fn lower_end(&self) -> Option<Dyadic> {
        self.end(&self.radius.negate(), Rounding::TowardNegativeInfinity)
    }

    fn upper_end(&self) -> Option<Dyadic> {
        self.end(&self.radius, Rounding::TowardPositiveInfinity)
    }

    fn end(&self, radius: &Dyadic, outward: Rounding) -> Option<Dyadic> {
        const PRECISION: u64 = 1 << 16;
        let exact = self.midpoint.add(radius);
        exact
            .or_else(|_| {
                let end = self.midpoint.add_rounded(radius, PRECISION, outward);
                end.map(|(end, _)| end)
            })
            .ok()
    }

    pub fn negate(&self) -> Ball {
        Ball {
            midpoint: self.midpoint.negate(),
            radius: self.radius.clone(),
        }
    }
}
