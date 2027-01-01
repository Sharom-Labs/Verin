//! Intervals around a value on which given polynomials keep their signs.

use std::cmp::Ordering;

use crate::counted;
use crate::limits::{Limit, Stop, Work};
use crate::point::{Coordinate, Point};
use crate::polynomial::{self, Polynomial};

/// A root of one of the polynomials of a cell.
struct Root {
    value: Coordinate,
    polynomial: usize,
}

/// An open interval or a single value of one variable, over fixed values of
/// the ones before, where the formula fails.
#[derive(Clone, Debug)]
pub(crate) struct Cell {
    /// `None` is infinite. Both ends are equal for a single value.
    pub(crate) lower: Option<Coordinate>,
    pub(crate) upper: Option<Coordinate>,
    pub(crate) is_point: bool,
    /// Those of `here` with a root at the lower and the upper end.
    pub(crate) lower_polynomials: Vec<Polynomial>,
    pub(crate) upper_polynomials: Vec<Polynomial>,
    /// Those of `here` with some root at or below the lower end, and at or
    /// above the upper end.
    pub(crate) beneath: Vec<Polynomial>,
    pub(crate) overhead: Vec<Polynomial>,
    /// Irreducible polynomials whose last variable is the cell's.
    pub(crate) here: Vec<Polynomial>,
    /// Irreducible polynomials in the variables before.
    pub(crate) before: Vec<Polynomial>,
}

/// Adds the irreducible factors of `p` that aren't there yet.
pub(super) fn insert_factors(
    list: &mut Vec<Polynomial>,
    p: &Polynomial,
    work: &Work<'_>,
) -> Result<(), Stop> {
    work.run().check()?;
    if polynomial::constant_value(p).is_some() {
        return Ok(());
    }
    for (factor, _) in counted::factor(p, work)?.factors {
        if polynomial::constant_value(&factor).is_none() && !list.contains(&factor) {
            list.push(factor);
        }
    }
    Ok(())
}

impl Cell {
    /// The cell around `value`, the next coordinate after `point`, on which
    /// the polynomials (irreducible, in variables up to the next) keep their
    /// signs.
    pub(super) fn around(
        point: &mut Point,
        value: &Coordinate,
        polynomials: &[Polynomial],
        work: &Work<'_>,
    ) -> Result<Cell, Stop> {
        let level = point.len();
        let (here, before): (Vec<Polynomial>, Vec<Polynomial>) = polynomials
            .iter()
            .cloned()
            .partition(|p| polynomial::degree_in(p, level) > 0);
        let mut value = value.clone();
        // The roots next to the value from below and above, and on it.
        let mut lower: Option<Coordinate> = None;
        let mut upper: Option<Coordinate> = None;
        let mut on = false;
        let mut roots: Vec<(Ordering, Root)> = Vec::new();
        for (index, p) in here.iter().enumerate() {
            if point.vanishes_on_line(p, work)? {
                return Err(Stop::Limit(Limit::VanishingPolynomial));
            }
            for mut root in point.real_roots(p, work)? {
                let side = point.compare(&mut root, &mut value, work)?;
                let nearest = match side {
                    Ordering::Equal => {
                        on = true;
                        None
                    }
                    Ordering::Less => Some((&mut lower, Ordering::Greater)),
                    Ordering::Greater => Some((&mut upper, Ordering::Less)),
                };
                if let Some((nearest, closer)) = nearest {
                    let replace = match nearest.as_mut() {
                        None => true,
                        Some(old) => point.compare(&mut root, old, work)? == closer,
                    };
                    if replace {
                        *nearest = Some(root.clone());
                    }
                }
                roots.push((
                    side,
                    Root {
                        value: root,
                        polynomial: index,
                    },
                ));
            }
        }
        if on {
            let vanishing: Vec<Polynomial> = collect(&here, |index| {
                roots
                    .iter()
                    .any(|(side, root)| *side == Ordering::Equal && root.polynomial == index)
            });
            let beneath = collect(&here, |index| {
                roots
                    .iter()
                    .any(|(side, root)| *side != Ordering::Greater && root.polynomial == index)
            });
            let overhead = collect(&here, |index| {
                roots
                    .iter()
                    .any(|(side, root)| *side != Ordering::Less && root.polynomial == index)
            });
            return Ok(Cell {
                lower: Some(value.clone()),
                upper: Some(value),
                is_point: true,
                lower_polynomials: vanishing.clone(),
                upper_polynomials: vanishing,
                beneath,
                overhead,
                here,
                before,
            });
        }
        let mut at_lower = vec![false; here.len()];
        let mut at_upper = vec![false; here.len()];
        let mut has_lower = vec![false; here.len()];
        let mut has_upper = vec![false; here.len()];
        for (side, root) in &mut roots {
            let (end, at, has) = if *side == Ordering::Less {
                (&mut lower, &mut at_lower, &mut has_lower)
            } else {
                (&mut upper, &mut at_upper, &mut has_upper)
            };
            has[root.polynomial] = true;
            if let Some(end) = end.as_mut()
                && point.compare(end, &mut root.value, work)? == Ordering::Equal
            {
                at[root.polynomial] = true;
            }
        }
        Ok(Cell {
            lower,
            upper,
            is_point: false,
            lower_polynomials: collect(&here, |index| at_lower[index]),
            upper_polynomials: collect(&here, |index| at_upper[index]),
            beneath: collect(&here, |index| has_lower[index]),
            overhead: collect(&here, |index| has_upper[index]),
            here,
            before,
        })
    }
}

fn collect(list: &[Polynomial], wanted: impl Fn(usize) -> bool) -> Vec<Polynomial> {
    list.iter()
        .enumerate()
        .filter(|(index, _)| wanted(*index))
        .map(|(_, p)| p.clone())
        .collect()
}
