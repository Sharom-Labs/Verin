//! The simplex method for bounded variables.

use std::cmp::Ordering;

use verin_arithmetic::Rational;
use verin_execution::Run;

use super::certificate::{FarkasCertificate, LinearConstraint, LinearRelation};
use super::form::LinearForm;
use super::infinitesimal::Extended;
use crate::limits::{Stop, Work};

/// Work for one entry of the tableau and each word in it.
const ENTRY: u64 = 64;

fn size(value: &Rational) -> u64 {
    value.numerator().bit_length() + value.denominator().bit_length()
}

/// What the simplex method found.
pub(crate) enum SimplexAnswer {
    Possible(Vec<Rational>),
    Impossible(FarkasCertificate),
}

/// Unknowns `0..original` are the variables, and unknown `original + i` is the
/// linear part of constraint `i`. Basic unknowns are written in the others.
struct Tableau {
    original: usize,
    /// `basic[r]`: the unknown that row `r` defines.
    basic: Vec<usize>,
    /// `row_of[u]`: the row that defines `u`, when it is basic.
    row_of: Vec<Option<usize>>,
    /// Coefficients over all unknowns; zero at basic ones.
    rows: Vec<Vec<Rational>>,
    lower: Vec<Option<Extended>>,
    upper: Vec<Option<Extended>>,
    value: Vec<Extended>,
}

/// Decides a conjunction of linear constraints in `count` variables.
pub(crate) fn solve(
    count: usize,
    constraints: &[LinearConstraint],
    work: &Work<'_>,
) -> Result<SimplexAnswer, Stop> {
    let run = work.run();
    // A constraint without variables can fail on its own.
    for (index, constraint) in constraints.iter().enumerate() {
        if constraint.form.is_constant() && !constraint.holds_at(&[], run)? {
            let mut multipliers = vec![Rational::ZERO; constraints.len()];
            multipliers[index] = if constraint.form.constant.signum() > 0 {
                Rational::ONE.negate()
            } else {
                Rational::ONE
            };
            return Ok(SimplexAnswer::Impossible(FarkasCertificate { multipliers }));
        }
    }
    let mut tableau = Tableau::new(count, constraints, work)?;
    loop {
        work.pivot()?;
        let Some((row, too_low)) = tableau.violated() else {
            return Ok(SimplexAnswer::Possible(tableau.rational_point(run)?));
        };
        match tableau.entering(row, too_low) {
            Some(column) => tableau.pivot(row, column, too_low, work)?,
            None => {
                return Ok(SimplexAnswer::Impossible(tableau.refutation(
                    row,
                    too_low,
                    constraints,
                )));
            }
        }
    }
}

impl Tableau {
    fn new(
        count: usize,
        constraints: &[LinearConstraint],
        work: &Work<'_>,
    ) -> Result<Tableau, Stop> {
        let unknowns = count + constraints.len();
        work.polynomials((unknowns * constraints.len()) as u64 * ENTRY)?;
        let mut tableau = Tableau {
            original: count,
            basic: Vec::with_capacity(constraints.len()),
            row_of: vec![None; unknowns],
            rows: Vec::with_capacity(constraints.len()),
            lower: vec![None; unknowns],
            upper: vec![None; unknowns],
            value: vec![Extended::ZERO; unknowns],
        };
        for (index, constraint) in constraints.iter().enumerate() {
            let unknown = count + index;
            let mut row = constraint.form.coefficients.clone();
            row.resize(unknowns, Rational::ZERO);
            tableau.rows.push(row);
            tableau.basic.push(unknown);
            tableau.row_of[unknown] = Some(index);
            // form + constant >= 0 bounds the linear part from below.
            let bound = constraint.form.constant.negate();
            match constraint.relation {
                LinearRelation::NonNegative => {
                    tableau.lower[unknown] = Some(Extended::new(bound, Rational::ZERO));
                }
                LinearRelation::Positive => {
                    tableau.lower[unknown] = Some(Extended::new(bound, Rational::ONE));
                }
                LinearRelation::Zero => {
                    let bound = Extended::new(bound, Rational::ZERO);
                    tableau.lower[unknown] = Some(bound.clone());
                    tableau.upper[unknown] = Some(bound);
                }
            }
        }
        Ok(tableau)
    }

    /// The row of the smallest basic unknown outside its bounds, and whether
    /// it is too low (Bland's rule).
    fn violated(&self) -> Option<(usize, bool)> {
        let mut found: Option<(usize, usize, bool)> = None;
        for (row, &unknown) in self.basic.iter().enumerate() {
            if found.is_some_and(|(smallest, _, _)| smallest < unknown) {
                continue;
            }
            let value = &self.value[unknown];
            if matches!(&self.lower[unknown], Some(b) if value.compare(b) == Ordering::Less) {
                found = Some((unknown, row, true));
            } else if matches!(&self.upper[unknown], Some(b) if value.compare(b) == Ordering::Greater)
            {
                found = Some((unknown, row, false));
            }
        }
        found.map(|(_, row, too_low)| (row, too_low))
    }

    /// The smallest nonbasic unknown that can move the row toward its bound.
    fn entering(&self, row: usize, too_low: bool) -> Option<usize> {
        (0..self.value.len()).find(|&column| {
            let coefficient = self.rows[row][column].signum();
            if self.row_of[column].is_some() || coefficient == 0 {
                return false;
            }
            let value = &self.value[column];
            if (coefficient > 0) == too_low {
                !matches!(&self.upper[column], Some(b) if value.compare(b) != Ordering::Less)
            } else {
                !matches!(&self.lower[column], Some(b) if value.compare(b) != Ordering::Greater)
            }
        })
    }

    /// Exchanges the basic unknown of `row`, moved to its violated bound, with
    /// the nonbasic `column`.
    fn pivot(
        &mut self,
        row: usize,
        column: usize,
        too_low: bool,
        work: &Work<'_>,
    ) -> Result<(), Stop> {
        let run = work.run();
        let length = self.rows[row].len() as u64;
        let bits = self.rows[row].iter().map(size).max().unwrap_or(0);
        work.polynomials(self.rows.len() as u64 * length * (1 + bits / 64) * ENTRY)?;
        let leaving = self.basic[row];
        let bound = if too_low {
            self.lower[leaving].clone()
        } else {
            self.upper[leaving].clone()
        };
        let Some(bound) = bound else {
            return Ok(());
        };
        let inverse = self.rows[row][column].reciprocal()?;
        let step = bound
            .subtract(&self.value[leaving], run)?
            .scale(&inverse, run)?;
        self.value[leaving] = bound;
        self.value[column] = self.value[column].add_scaled(&Rational::ONE, &step, run)?;
        for (other, &unknown) in self.basic.iter().enumerate() {
            if other != row && !self.rows[other][column].is_zero() {
                self.value[unknown] =
                    self.value[unknown].add_scaled(&self.rows[other][column], &step, run)?;
            }
        }
        // leaving = a * column + rest, so column = leaving / a - rest / a.
        let mut new_row = Vec::with_capacity(self.rows[row].len());
        let factor = inverse.negate();
        for (index, coefficient) in self.rows[row].iter().enumerate() {
            new_row.push(if index == leaving {
                inverse.clone()
            } else if index == column {
                Rational::ZERO
            } else {
                coefficient.multiply(&factor, run)?
            });
        }
        for other in 0..self.rows.len() {
            run.check()?;
            if other == row || self.rows[other][column].is_zero() {
                continue;
            }
            let factor = std::mem::replace(&mut self.rows[other][column], Rational::ZERO);
            for (target, source) in self.rows[other].iter_mut().zip(&new_row) {
                if !source.is_zero() {
                    *target = target.add(&source.multiply(&factor, run)?, run)?;
                }
            }
        }
        self.rows[row] = new_row;
        self.basic[row] = column;
        self.row_of[column] = Some(row);
        self.row_of[leaving] = None;
        Ok(())
    }

    /// The row says `basic = Σ a_j u_j` with every `u_j` at the bound that
    /// stops it, so those bounds and the violated one add up to a
    /// contradiction. Only linear parts of constraints have bounds.
    fn refutation(
        &self,
        row: usize,
        too_low: bool,
        constraints: &[LinearConstraint],
    ) -> FarkasCertificate {
        let mut multipliers = vec![Rational::ZERO; constraints.len()];
        // Too low: basic - Σ a_j u_j = 0 is a sum of (basic - its lower bound)
        // times 1 and (u_j - bound) times -a_j. Otherwise the negative of it.
        let orient = |value: &Rational| {
            if too_low {
                value.clone()
            } else {
                value.negate()
            }
        };
        if let Some(index) = self.basic[row].checked_sub(self.original) {
            multipliers[index] = orient(&Rational::ONE);
        }
        for (unknown, coefficient) in self.rows[row].iter().enumerate() {
            if let Some(index) = unknown.checked_sub(self.original)
                && !coefficient.is_zero()
            {
                multipliers[index] = orient(&coefficient.negate());
            }
        }
        FarkasCertificate { multipliers }
    }

    /// The variables with `ε` replaced by a rational small enough for every
    /// bound.
    fn rational_point(&self, run: &Run) -> Result<Vec<Rational>, Stop> {
        let mut epsilon = Rational::ONE;
        for unknown in 0..self.value.len() {
            let value = &self.value[unknown];
            for (bound, is_lower) in [(&self.lower[unknown], true), (&self.upper[unknown], false)] {
                let Some(bound) = bound else { continue };
                let (small, large) = if is_lower {
                    (bound, value)
                } else {
                    (value, bound)
                };
                // small.standard + small.inf ε <= large.standard + large.inf ε
                // holds for every ε up to the gap over the excess.
                let gap = large.standard.subtract(&small.standard, run)?;
                let excess = small.infinitesimal.subtract(&large.infinitesimal, run)?;
                if gap.signum() > 0 && excess.signum() > 0 {
                    epsilon = epsilon.min(gap.divide(&excess, run)?);
                }
            }
        }
        let mut point = Vec::with_capacity(self.original);
        for value in &self.value[..self.original] {
            point.push(
                value
                    .standard
                    .add(&value.infinitesimal.multiply(&epsilon, run)?, run)?,
            );
        }
        Ok(point)
    }
}

/// What minimizing a linear form over a closed polyhedron found.
pub(crate) enum ClosedOptimum {
    Empty,
    /// A direction in which the form falls forever.
    Unbounded(Vec<Rational>),
    /// Multipliers `λ` with `objective = value + Σ λ_i form_i`.
    Minimum(Vec<Rational>),
}

/// Minimizes `objective` where all constraints hold, strict ones read as
/// weak. Bland's rule again; the last unknown is the objective, without
/// bounds, so it stays basic.
pub(crate) fn minimize_closed(
    count: usize,
    constraints: &[LinearConstraint],
    objective: &LinearForm,
    work: &Work<'_>,
) -> Result<ClosedOptimum, Stop> {
    let run = work.run();
    let mut rows: Vec<LinearConstraint> = constraints
        .iter()
        .map(|constraint| LinearConstraint {
            form: constraint.form.clone(),
            relation: match constraint.relation {
                LinearRelation::Zero => LinearRelation::Zero,
                _ => LinearRelation::NonNegative,
            },
        })
        .collect();
    if let SimplexAnswer::Impossible(_) = solve(count, &rows, work)? {
        return Ok(ClosedOptimum::Empty);
    }
    rows.push(LinearConstraint {
        form: objective.clone(),
        relation: LinearRelation::NonNegative,
    });
    let goal = count + constraints.len();
    let mut tableau = Tableau::new(count, &rows, work)?;
    tableau.lower[goal] = None;
    while let Some((row, too_low)) = tableau.violated() {
        work.pivot()?;
        let Some(column) = tableau.entering(row, too_low) else {
            return Ok(ClosedOptimum::Empty);
        };
        tableau.pivot(row, column, too_low, work)?;
    }
    loop {
        work.pivot()?;
        let Some(goal_row) = tableau.row_of[goal] else {
            return Err(Stop::Limit(crate::Limit::CertificateRejected));
        };
        // Raising the objective's negative is lowering the objective.
        let Some(column) = tableau.entering(goal_row, false) else {
            let mut multipliers = vec![Rational::ZERO; constraints.len()];
            for (index, multiplier) in multipliers.iter_mut().enumerate() {
                *multiplier = tableau.rows[goal_row][count + index].clone();
            }
            return Ok(ClosedOptimum::Minimum(multipliers));
        };
        let falls = tableau.rows[goal_row][column].signum() > 0;
        match tableau.leaving(column, falls, run)? {
            Some((row, too_low)) => tableau.pivot(row, column, too_low, work)?,
            None => return Ok(ClosedOptimum::Unbounded(tableau.ray(column, falls))),
        }
    }
}

impl Tableau {
    /// The row that first stops `column` from falling (or rising), and whether
    /// at its lower bound; the smallest unknown among equals.
    fn leaving(
        &self,
        column: usize,
        falls: bool,
        run: &Run,
    ) -> Result<Option<(usize, bool)>, Stop> {
        let mut best: Option<(Rational, usize, usize, bool)> = None;
        for (row, &unknown) in self.basic.iter().enumerate() {
            let coefficient = &self.rows[row][column];
            if coefficient.is_zero() {
                continue;
            }
            let too_low = (coefficient.signum() > 0) == falls;
            let bound = if too_low {
                &self.lower[unknown]
            } else {
                &self.upper[unknown]
            };
            let Some(bound) = bound else { continue };
            let room = self.value[unknown]
                .standard
                .subtract(&bound.standard, run)?
                .divide(coefficient, run)?
                .abs();
            let better = match &best {
                None => true,
                Some((least, _, smallest, _)) => match room.cmp(least) {
                    Ordering::Less => true,
                    Ordering::Equal => unknown < *smallest,
                    Ordering::Greater => false,
                },
            };
            if better {
                best = Some((room, row, unknown, too_low));
            }
        }
        Ok(best.map(|(_, row, _, too_low)| (row, too_low)))
    }

    /// How the variables move when the nonbasic `column` falls (or rises).
    fn ray(&self, column: usize, falls: bool) -> Vec<Rational> {
        let orient = |value: &Rational| if falls { value.negate() } else { value.clone() };
        (0..self.original)
            .map(|variable| match self.row_of[variable] {
                Some(row) => orient(&self.rows[row][column]),
                None if variable == column => orient(&Rational::ONE),
                None => Rational::ZERO,
            })
            .collect()
    }
}
