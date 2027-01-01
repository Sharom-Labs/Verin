//! Why a covered line stays covered around the point below it.
//!
//! McCallum's theorem ("An improved projection operation for cylindrical
//! algebraic decomposition", 1998, Theorem 2) asks for more than constant
//! signs of the discriminant: its *order* of vanishing must be constant on the
//! cell below. Constant signs of the irreducible factors collected here are
//! enough all the same, in any number of variables, by induction:
//!
//! - In one variable the cells are points and open intervals, and a nonzero
//!   polynomial whose sign doesn't change on one has constant order there
//!   (zero on an interval).
//! - Let all polynomials asked for over a connected cell `S` have constant
//!   order on it. Orders add up in products, so discriminants and resultants
//!   have constant order as well. An irreducible `p` of the next variable has
//!   constant degree over `S` and doesn't vanish on a line, since the first
//!   coefficient that isn't zero at the point is among the polynomials. So the
//!   theorem applies to `p`, and to `p q` with discriminant
//!   `disc(p) disc(q) res(p, q)^2`: the roots are continuous functions, two of
//!   them are equal everywhere or nowhere, and `p` has constant order on each.
//!   Between its roots its order is zero. Hence every polynomial of the next
//!   level has constant order on the next cell, and the induction goes on.
//!
//! The induction needs the discriminant and the coefficients of *every*
//! polynomial of a cell at every level, also of those without a real root, and
//! the stop at a polynomial that vanishes on a line. To leave any of them out,
//! for example because of an equation, needs a proof of its own.

use super::cell::{Cell, insert_factors};
use crate::limits::{Limit, Stop, Work};
use crate::point::Point;
use crate::polynomial::{self, Polynomial};

/// Irreducible polynomials in the variables before the line's: while `point`
/// moves without changing their signs, the cells, in order from below and
/// together covering the line, keep covering it, and the formula keeps
/// failing in each (Algorithm 4 of the paper on coverings).
pub(super) fn characterize(
    point: &mut Point,
    cells: &[Cell],
    work: &Work<'_>,
) -> Result<Vec<Polynomial>, Stop> {
    let level = point.len();
    let run = work.run();
    let mut result = Vec::new();
    for cell in cells {
        for p in &cell.before {
            insert_factors(&mut result, p, work)?;
        }
        for p in &cell.here {
            if polynomial::degree_in(p, level) >= 2
                && let Some(discriminant) = p.discriminant(level, run)?
            {
                insert_factors(&mut result, &discriminant, work)?;
            }
            required_coefficients(point, p, level, &mut result, work)?;
        }
        // No other root may cross an end of the cell.
        let pairs = cell
            .lower_polynomials
            .iter()
            .flat_map(|p| cell.beneath.iter().map(move |q| (p, q)))
            .chain(
                cell.upper_polynomials
                    .iter()
                    .flat_map(|p| cell.overhead.iter().map(move |q| (p, q))),
            );
        for (p, q) in pairs {
            if p != q {
                insert_factors(&mut result, &p.resultant(q, level, run)?, work)?;
            }
        }
    }
    // Neighboring cells keep overlapping.
    for pair in cells.windows(2) {
        for p in &pair[0].upper_polynomials {
            for q in &pair[1].lower_polynomials {
                if p != q {
                    insert_factors(&mut result, &p.resultant(q, level, run)?, work)?;
                }
            }
        }
    }
    if result.len() as u64 > work.limits().projection_polynomials {
        return Err(Stop::Limit(Limit::ProjectionPolynomials));
    }
    Ok(result)
}

/// Coefficients from the highest on, up to one that isn't zero at the point:
/// then the degree stays the same nearby.
fn required_coefficients(
    point: &mut Point,
    p: &Polynomial,
    level: usize,
    result: &mut Vec<Polynomial>,
    work: &Work<'_>,
) -> Result<(), Stop> {
    let mut rest = p.clone();
    while !rest.is_zero() {
        let leading = polynomial::leading_in(&rest, level)?;
        insert_factors(result, &leading, work)?;
        if point.sign_of(&leading, work)? != 0 {
            return Ok(());
        }
        rest = polynomial::without_leading(&rest, level)?;
    }
    Err(Stop::Limit(Limit::VanishingPolynomial))
}
