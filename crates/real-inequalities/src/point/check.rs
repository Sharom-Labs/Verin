//! Checking a point and a formula at it.

use super::{Coordinate, Point};
use crate::formula::Formula;
use crate::limits::{Stop, Work};
use crate::polynomial;

impl Point {
    /// Whether every algebraic coordinate is what it says: one root of its
    /// polynomial in its interval, counted by Sturm's theorem, with a change
    /// of sign, over the coordinates before it.
    ///
    /// In Lean the root exists by `intermediate_value_Ioo`, and the signs of
    /// the other polynomials at it follow from rational enclosures, or from a
    /// multiple of the defining polynomial where the sign is zero.
    pub(crate) fn is_valid(&self, work: &Work<'_>) -> Result<bool, Stop> {
        let mut prefix = Point::new(self.variable_count);
        for (index, coordinate) in self.coordinates.iter().enumerate() {
            if let Coordinate::Algebraic(found) = coordinate {
                let p = &found.polynomial;
                if found.lower >= found.upper || polynomial::main_variable(p) != Some(index) {
                    return Ok(false);
                }
                let leading = polynomial::leading_in(p, index)?;
                if prefix.sign_of(&leading, work)? == 0 {
                    return Ok(false);
                }
                let low = prefix.sign_over(p, index, &found.lower, work)?;
                let high = prefix.sign_over(p, index, &found.upper, work)?;
                if low * high != -1 {
                    return Ok(false);
                }
                if polynomial::degree_in(p, index) > 1 {
                    let normal = prefix.square_free(p, index, work)?;
                    if polynomial::degree_in(&normal, index) != polynomial::degree_in(p, index) {
                        return Ok(false);
                    }
                    if prefix.count_roots(&normal, index, &found.lower, &found.upper, work)? != 1 {
                        return Ok(false);
                    }
                }
            }
            prefix.push(coordinate.clone());
        }
        Ok(true)
    }

    /// Whether `formula` holds at the point, which gives every variable a
    /// value.
    pub(crate) fn satisfies(&mut self, formula: &Formula, work: &Work<'_>) -> Result<bool, Stop> {
        let truth = formula.truth(&mut |atom| Ok(Some(self.sign_of(atom.polynomial(), work)?)))?;
        Ok(truth == Some(true))
    }
}
