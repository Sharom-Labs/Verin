//! The search, its record, and the replay of the record.

use super::cell::{Cell, insert_factors};
use super::characterization::characterize;
use super::cover::{Coverage, coverage};
use crate::formula::{Atom, Formula};
use crate::limits::{Limit, Stop, Work};
use crate::point::{Coordinate, Point};
use crate::polynomial::{self, Polynomial};

/// Values of one variable, over fixed values of the ones before, such that
/// the formula fails around each and these surroundings cover the line.
///
/// Each value has the node of the next variable, or `None` when the formula
/// fails whatever the later variables are.
///
/// The record holds no polynomials and no intervals: a replay computes them,
/// and needs projections, root isolation, and McCallum's delineability
/// theorem. The last is what Lean would need; Mathlib doesn't have it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoveringNode {
    pub(crate) values: Vec<(Coordinate, Option<CoveringNode>)>,
}

impl CoveringNode {
    /// The number of values in this node and all below it.
    pub fn size(&self) -> usize {
        self.values
            .iter()
            .map(|(_, next)| 1 + next.as_ref().map_or(0, CoveringNode::size))
            .sum()
    }

    pub fn values(&self) -> &[(Coordinate, Option<CoveringNode>)] {
        &self.values
    }
}

pub(crate) enum CoveringAnswer {
    /// Values of the first variables; the formula holds whatever the others
    /// are.
    Possible(Point),
    Impossible(CoveringNode),
}

enum Found {
    Possible(Point),
    /// The record, and the polynomials that keep it valid.
    Impossible(CoveringNode, Vec<Polynomial>),
}

/// Looks for a solution of `formula` in `count` variables, which mentions at
/// least one.
pub(crate) fn search(
    formula: &Formula,
    count: usize,
    work: &Work<'_>,
) -> Result<CoveringAnswer, Stop> {
    let mut point = Point::new(count);
    Ok(match cover_line(formula, &mut point, work)? {
        Found::Possible(point) => CoveringAnswer::Possible(point),
        Found::Impossible(node, _) => CoveringAnswer::Impossible(node),
    })
}

fn cover_line(formula: &Formula, point: &mut Point, work: &Work<'_>) -> Result<Found, Stop> {
    let mut cells: Vec<Cell> = Vec::new();
    let mut values: Vec<(Coordinate, Option<CoveringNode>)> = Vec::new();
    loop {
        let value = match coverage(point, &mut cells, work)? {
            Coverage::Complete(chain) => {
                let ordered: Vec<Cell> = chain.iter().map(|&index| cells[index].clone()).collect();
                let reasons = characterize(point, &ordered, work)?;
                let node = CoveringNode {
                    values: chain.iter().map(|&index| values[index].clone()).collect(),
                };
                return Ok(Found::Impossible(node, reasons));
            }
            Coverage::Missing(value) => value,
        };
        work.covering_interval()?;
        point.push(value.clone());
        let found = at_value(formula, point, work);
        point.pop();
        let (next, polynomials) = match found? {
            Found::Possible(solution) => return Ok(Found::Possible(solution)),
            Found::Impossible(node, polynomials) => {
                // An empty node stands for "fails right here".
                ((!node.values.is_empty()).then_some(node), polynomials)
            }
        };
        cells.push(Cell::around(point, &value, &polynomials, work)?);
        values.push((value, next));
    }
}

fn at_value(formula: &Formula, point: &mut Point, work: &Work<'_>) -> Result<Found, Stop> {
    match truth_so_far(formula, point, work)? {
        Some(true) => Ok(Found::Possible(point.clone())),
        Some(false) => Ok(Found::Impossible(
            CoveringNode { values: Vec::new() },
            explanation(formula, point, work)?,
        )),
        None if point.len() < point.variable_count() => cover_line(formula, point, work),
        None => Err(Stop::Limit(Limit::CertificateRejected)),
    }
}

fn sign_so_far(atom: &Atom, point: &mut Point, work: &Work<'_>) -> Result<Option<i32>, Stop> {
    match polynomial::main_variable(atom.polynomial()) {
        Some(variable) if variable >= point.len() => Ok(None),
        _ => Ok(Some(point.sign_of(atom.polynomial(), work)?)),
    }
}

fn truth_so_far(
    formula: &Formula,
    point: &mut Point,
    work: &Work<'_>,
) -> Result<Option<bool>, Stop> {
    formula.truth(&mut |atom| sign_so_far(atom, point, work))
}

/// Irreducible polynomials whose signs at the point make a false formula
/// false: one false part of an "and", all parts of an "or".
fn explanation(
    formula: &Formula,
    point: &mut Point,
    work: &Work<'_>,
) -> Result<Vec<Polynomial>, Stop> {
    let mut list = Vec::new();
    explain(formula, point, &mut list, work)?;
    Ok(list)
}

fn explain(
    formula: &Formula,
    point: &mut Point,
    list: &mut Vec<Polynomial>,
    work: &Work<'_>,
) -> Result<(), Stop> {
    match formula {
        Formula::True | Formula::False => Ok(()),
        Formula::Atom(atom) => insert_factors(list, atom.polynomial(), work),
        Formula::Any(parts) => {
            for part in parts {
                explain(part, point, list, work)?;
            }
            Ok(())
        }
        Formula::All(parts) => {
            // The false part of lowest degree.
            let mut best: Option<(u64, &Formula)> = None;
            for part in parts {
                if truth_so_far(part, point, work)? != Some(false) {
                    continue;
                }
                let degree: u64 = part
                    .atoms()
                    .iter()
                    .filter_map(|atom| atom.polynomial().total_degree())
                    .sum();
                if best.is_none_or(|(least, _)| degree < least) {
                    best = Some((degree, part));
                }
            }
            match best {
                Some((_, part)) => explain(part, point, list, work),
                None => Err(Stop::Limit(Limit::CertificateRejected)),
            }
        }
    }
}

/// Checks a record without searching: at each value the formula fails or the
/// next node is valid, the cells computed anew around the values cover the
/// line in the order given, and so on down to the first variable.
pub(crate) fn replay(
    node: &CoveringNode,
    formula: &Formula,
    count: usize,
    work: &Work<'_>,
) -> Result<bool, Stop> {
    let mut point = Point::new(count);
    Ok(replay_line(node, formula, &mut point, work)?.is_some())
}

fn replay_line(
    node: &CoveringNode,
    formula: &Formula,
    point: &mut Point,
    work: &Work<'_>,
) -> Result<Option<Vec<Polynomial>>, Stop> {
    if point.len() >= point.variable_count() || node.values.is_empty() {
        return Ok(None);
    }
    let mut cells = Vec::with_capacity(node.values.len());
    for (value, next) in &node.values {
        point.push(value.clone());
        let reasons = if !point.is_valid(work)? {
            None
        } else {
            match next {
                Some(next) => replay_line(next, formula, point, work)?,
                None if truth_so_far(formula, point, work)? == Some(false) => {
                    Some(explanation(formula, point, work)?)
                }
                None => None,
            }
        };
        point.pop();
        let Some(reasons) = reasons else {
            return Ok(None);
        };
        cells.push(Cell::around(point, value, &reasons, work)?);
    }
    match coverage(point, &mut cells, work)? {
        Coverage::Complete(chain) => {
            let ordered: Vec<Cell> = chain.iter().map(|&index| cells[index].clone()).collect();
            Ok(Some(characterize(point, &ordered, work)?))
        }
        Coverage::Missing(_) => Ok(None),
    }
}
