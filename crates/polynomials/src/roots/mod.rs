//! Exact root isolation for integer polynomials in one variable.
//!
//! - Real roots: Descartes' rule of signs with bisection (Vincent, Collins,
//!   and Akritas) finds disjoint isolating intervals with dyadic endpoints;
//!   [`IntegerPolynomial::real_root_count`] counts by Sturm's theorem, an
//!   independent method the checker uses to confirm each interval.
//! - Non-real roots: the argument principle on rectangles, with the winding
//!   number read from Cauchy indices computed by Sturm sequences along the
//!   edges ([`IntegerPolynomial::complex_root_count`]); a quadtree search
//!   finds disjoint isolating boxes in the upper half-plane, and the lower
//!   half-plane holds their conjugates. From degree 12, numerical
//!   approximations certified by Gerschgorin discs usually give the boxes
//!   first; the search runs when they do not certify.
//! - Refinement shrinks an interval or a box to any width, keeping exactly
//!   one root inside.
//!
//! Root order (proposed, see docs/design/algebraic-numbers.md): real roots
//! ascending, then non-real roots by real part, then by the magnitude of the
//! imaginary part, the one with negative imaginary part first, so conjugate
//! pairs are adjacent. Roots are counted with multiplicity by callers; the
//! functions here take square-free polynomials.
//!
//! These are search algorithms: their answers are certified by the counts,
//! not by proofs of the search code.

mod complex;
mod descartes;
mod edges;
mod gaussian;
mod inclusion;
mod newton;
mod order;
mod real;
mod rounded_real;
mod sturm;
mod ties;

use verin_arithmetic::Rational;

pub use order::{RootLocation, compare_roots};

/// An isolating interval of one real root: either the exact rational root
/// (`lower == upper`), or the open interval `(lower, upper)` holding
/// exactly one root, with the polynomial nonzero and of opposite signs at
/// the two endpoints.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RealInterval {
    pub lower: Rational,
    pub upper: Rational,
}

impl RealInterval {
    pub fn is_exact(&self) -> bool {
        self.lower == self.upper
    }
}

/// An open isolating box of one non-real root: exactly one root of the
/// polynomial lies in `(real_lower, real_upper) × (imaginary_lower,
/// imaginary_upper)`, none on its boundary, and the box does not meet the
/// real axis.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ComplexBox {
    pub real_lower: Rational,
    pub real_upper: Rational,
    pub imaginary_lower: Rational,
    pub imaginary_upper: Rational,
}

impl ComplexBox {
    /// The mirror image in the real axis: it isolates the conjugate root.
    pub fn conjugate(&self) -> ComplexBox {
        ComplexBox {
            real_lower: self.real_lower.clone(),
            real_upper: self.real_upper.clone(),
            imaginary_lower: self.imaginary_upper.negate(),
            imaginary_upper: self.imaginary_lower.negate(),
        }
    }
}

/// Every root of a square-free polynomial, isolated and in root order:
/// `real` ascending, then `complex` (see the module documentation).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RootIsolation {
    pub real: Vec<RealInterval>,
    pub complex: Vec<ComplexBox>,
}

impl RootIsolation {
    /// The number of roots.
    pub fn len(&self) -> usize {
        self.real.len() + self.complex.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The location of the root at `index` in root order.
    pub fn location(&self, index: usize) -> Option<RootLocation> {
        if index < self.real.len() {
            Some(RootLocation::Real(self.real[index].clone()))
        } else {
            self.complex
                .get(index - self.real.len())
                .map(|found| RootLocation::Complex(found.clone()))
        }
    }
}
