//! Whether intervals cover the line, and a value they leave out.

use std::cmp::Ordering;

use super::cell::Cell;
use crate::limits::{Limit, Stop, Work};
use crate::point::{Coordinate, Point, gap};

/// What the intervals leave.
pub(super) enum Coverage {
    /// Indices of cells that cover the line, from below, neighbors
    /// overlapping or meeting in a single value that has its own cell.
    Complete(Vec<usize>),
    Missing(Coordinate),
}

/// Walks up the line over `point`, always taking the cell that reaches
/// farthest.
pub(super) fn coverage(
    point: &mut Point,
    cells: &mut [Cell],
    work: &Work<'_>,
) -> Result<Coverage, Stop> {
    let mut chain: Vec<usize> = Vec::new();
    // Everything below `reached` is covered; `reached` itself only after its
    // own cell was taken.
    let mut reached: Option<Coordinate> = None;
    let mut reached_is_covered = false;
    loop {
        work.run().check()?;
        let mut best: Option<usize> = None;
        for index in 0..cells.len() {
            if !starts_in_time(
                point,
                &mut cells[index],
                &mut reached,
                reached_is_covered,
                work,
            )? {
                continue;
            }
            let better = match best {
                None => true,
                Some(old) => reaches_farther(point, cells, index, old, work)?,
            };
            if better {
                best = Some(index);
            }
        }
        if let Some(index) = best {
            if chain.len() == cells.len() {
                // Each cell reaches farther than the one before.
                return Err(Stop::Limit(Limit::CertificateRejected));
            }
            chain.push(index);
            if cells[index].is_point {
                reached_is_covered = true;
            } else if cells[index].upper.is_none() {
                return Ok(Coverage::Complete(chain));
            } else {
                reached = cells[index].upper.clone();
                reached_is_covered = false;
            }
            continue;
        }
        return missing(point, cells, reached, reached_is_covered, work).map(Coverage::Missing);
    }
}

/// Whether the cell covers something new right at the frontier.
fn starts_in_time(
    point: &mut Point,
    cell: &mut Cell,
    reached: &mut Option<Coordinate>,
    reached_is_covered: bool,
    work: &Work<'_>,
) -> Result<bool, Stop> {
    let Some(reached) = reached else {
        return Ok(cell.lower.is_none());
    };
    // The upper end must lie beyond the frontier.
    let beyond = match &mut cell.upper {
        None => Ordering::Greater,
        Some(upper) => point.compare(upper, reached, work)?,
    };
    if cell.is_point {
        return Ok(!reached_is_covered && beyond == Ordering::Equal);
    }
    if beyond != Ordering::Greater {
        return Ok(false);
    }
    Ok(match &mut cell.lower {
        None => true,
        Some(lower) => match point.compare(lower, reached, work)? {
            Ordering::Less => true,
            Ordering::Equal => reached_is_covered,
            Ordering::Greater => false,
        },
    })
}

fn reaches_farther(
    point: &mut Point,
    cells: &mut [Cell],
    index: usize,
    old: usize,
    work: &Work<'_>,
) -> Result<bool, Stop> {
    // A single value reaches least.
    if cells[index].is_point || cells[old].is_point {
        return Ok(!cells[index].is_point);
    }
    let Some(mut new_upper) = cells[index].upper.clone() else {
        return Ok(true);
    };
    let Some(mut old_upper) = cells[old].upper.clone() else {
        return Ok(false);
    };
    let ordering = point.compare(&mut new_upper, &mut old_upper, work)?;
    cells[index].upper = Some(new_upper);
    cells[old].upper = Some(old_upper);
    Ok(ordering == Ordering::Greater)
}

/// A value at or right after the frontier that no cell covers: rational when
/// a whole interval is left out, and the frontier itself otherwise.
fn missing(
    point: &mut Point,
    cells: &mut [Cell],
    reached: Option<Coordinate>,
    reached_is_covered: bool,
    work: &Work<'_>,
) -> Result<Coordinate, Stop> {
    let mut reached = reached;
    let mut next: Option<Coordinate> = None;
    let mut next_starts_here = false;
    for cell in cells.iter_mut() {
        let Some(lower) = &mut cell.lower else {
            continue;
        };
        if let Some(reached) = &mut reached {
            match point.compare(lower, reached, work)? {
                Ordering::Less => continue,
                Ordering::Equal => {
                    next_starts_here |= !cell.is_point;
                    continue;
                }
                Ordering::Greater => {}
            }
        }
        let closer = match &mut next {
            None => true,
            Some(old) => point.compare(lower, old, work)? == Ordering::Less,
        };
        if closer {
            next = Some(lower.clone());
        }
    }
    if let Some(value) = &reached
        && next_starts_here
        && !reached_is_covered
    {
        // Only the value between two cells is left out.
        return Ok(value.clone());
    }
    // `next` may have been copied before its interval was narrowed.
    if let (Some(low), Some(high)) = (&mut reached, &mut next) {
        point.compare(low, high, work)?;
    }
    Ok(Coordinate::Rational(gap(
        reached.as_ref(),
        next.as_ref(),
        work.run(),
    )?))
}
