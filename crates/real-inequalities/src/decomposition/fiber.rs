//! One more coordinate for a point, such that a formula holds.

use super::lifting::{CellPlace, Stack};
use crate::formula::Formula;
use crate::limits::{Stop, Work};
use crate::point::{Coordinate, Point};
use crate::polynomial;

/// A value of the next variable for which `formula`, in the variables up to
/// it, holds; rational if possible. Nothing is projected: the coordinates
/// before are fixed, so the roots of the polynomials cut the line into pieces
/// on which every sign is constant.
pub(crate) fn solve_fiber(
    point: &mut Point,
    formula: &Formula,
    work: &Work<'_>,
) -> Result<Option<Coordinate>, Stop> {
    let level = point.len();
    let mut polynomials = Vec::new();
    for atom in formula.atoms() {
        let p = atom.polynomial();
        if polynomial::degree_in(p, level) > 0 && !polynomials.contains(&p) {
            polynomials.push(p);
        }
    }
    let mut stack = Stack::new(polynomials.len());
    for (index, p) in polynomials.iter().enumerate() {
        if point.vanishes_on_line(p, work)? {
            continue;
        }
        for root in point.real_roots(p, work)? {
            stack.insert(point, root, index, work)?;
        }
    }
    let cells = stack.cells(work)?;
    for wanted_section in [false, true] {
        for (place, _) in &cells {
            if matches!(place, CellPlace::Section(_)) != wanted_section {
                continue;
            }
            work.cell()?;
            let sample = stack.sample(place, work)?;
            point.push(sample);
            let holds = point.satisfies(formula, work);
            // Signs at the point may have narrowed the coordinate.
            let narrowed = point.coordinates().last().cloned();
            point.pop();
            if holds? {
                return Ok(narrowed);
            }
        }
    }
    Ok(None)
}
