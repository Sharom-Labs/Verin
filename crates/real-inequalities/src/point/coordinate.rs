//! One coordinate of a point.

use verin_arithmetic::Rational;

use crate::polynomial::Polynomial;

/// A real coordinate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Coordinate {
    Rational(Rational),
    Algebraic(AlgebraicCoordinate),
}

/// The root of `polynomial` in the open interval `(lower, upper)`.
///
/// The polynomial is in the variables up to this coordinate's own, the
/// rational coordinates before it already put in. At the coordinates before
/// it, its leading coefficient in its own variable is nonzero, it has exactly
/// one root in the interval, that root is simple, and the ends are not roots.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AlgebraicCoordinate {
    pub(crate) polynomial: Polynomial,
    pub(crate) lower: Rational,
    pub(crate) upper: Rational,
}

impl AlgebraicCoordinate {
    pub fn polynomial(&self) -> &Polynomial {
        &self.polynomial
    }

    pub fn lower(&self) -> &Rational {
        &self.lower
    }

    pub fn upper(&self) -> &Rational {
        &self.upper
    }
}

impl Coordinate {
    /// Rational numbers around the value: equal for a rational coordinate,
    /// strictly around it otherwise.
    pub fn bounds(&self) -> (&Rational, &Rational) {
        match self {
            Coordinate::Rational(value) => (value, value),
            Coordinate::Algebraic(found) => (&found.lower, &found.upper),
        }
    }

    pub(crate) fn is_rational(&self) -> bool {
        matches!(self, Coordinate::Rational(_))
    }
}
