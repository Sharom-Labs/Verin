//! Points of real space with rational and algebraic coordinates, and the
//! exact signs of polynomials there.
//!
//! An algebraic coordinate `α_k` is the one root, in an open rational
//! interval, of a polynomial in `x_0, ..., x_k` taken at the coordinates
//! before it. No primitive element and no factorization over an extension is
//! needed: whether `q(α) = 0` is decided by a greatest common divisor over the
//! coordinates before the last one, whose leading coefficients are decided the
//! same way (the dynamic evaluation of Della Dora, Dicrescenzo, and Duval,
//! "About a new method for computing in algebraic number fields", 1985; the
//! recursive form is Collins's in "Quantifier elimination for real closed
//! fields by cylindrical algebraic decomposition", 1975).

mod check;
mod coordinate;
mod interval;
mod roots;
mod signs;
mod tower;

pub use coordinate::{AlgebraicCoordinate, Coordinate};
use interval::Interval;
pub(crate) use interval::gap;

use crate::polynomial::Polynomial;

/// The first coordinates of a point; later variables are free.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Point {
    variable_count: usize,
    coordinates: Vec<Coordinate>,
}

impl Point {
    /// The point without coordinates, for polynomials in `variable_count`
    /// variables.
    pub fn new(variable_count: usize) -> Point {
        Point {
            variable_count,
            coordinates: Vec::new(),
        }
    }

    pub fn variable_count(&self) -> usize {
        self.variable_count
    }

    pub fn coordinates(&self) -> &[Coordinate] {
        &self.coordinates
    }

    pub(crate) fn push(&mut self, coordinate: Coordinate) {
        self.coordinates.push(coordinate);
    }

    pub(crate) fn pop(&mut self) {
        self.coordinates.pop();
    }

    pub(crate) fn len(&self) -> usize {
        self.coordinates.len()
    }

    /// The polynomial of the coordinate at `index`, when it is algebraic.
    fn defining(&self, index: usize) -> Option<&Polynomial> {
        match &self.coordinates[index] {
            Coordinate::Rational(_) => None,
            Coordinate::Algebraic(found) => Some(&found.polynomial),
        }
    }
}
