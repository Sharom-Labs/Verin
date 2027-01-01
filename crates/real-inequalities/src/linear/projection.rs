//! The shadow of a polyhedron: "there is `x` such that ..." for linear
//! conditions, by Fourier's and Motzkin's elimination.

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;
use verin_polynomials::{Monomial, PolynomialError};

use super::certificate::{LinearConstraint, LinearRelation};
use super::form::LinearForm;
use super::simplex::{self, SimplexAnswer};
use super::system::{LinearSystem, read};
use crate::decide::{Outcome, check_ring, settle};
use crate::formula::Formula;
use crate::limits::{Limit, Limits, Stop, Work};
use crate::polynomial::{ORDER, Polynomial};
use crate::sign_set::SignSet;

/// Conditions on the other variables that hold exactly where values for the
/// `eliminated` ones exist that satisfy `formula`, a conjunction of linear
/// conditions in `count` variables. `Ok(None)` when it isn't one.
///
/// An equation is solved for a variable first; then each pair of a lower and
/// an upper bound gives a condition, strict when one of them is. Conditions
/// that follow from the others are removed, by the simplex method. A `!=` on
/// an eliminated variable is split into `<` or `>`.
pub fn project_linear(
    formula: &Formula,
    count: usize,
    eliminated: &[usize],
    limits: &Limits,
    run: &Run,
) -> Result<Option<Outcome<Formula>>, PolynomialError> {
    check_ring(formula, count)?;
    if *formula == Formula::False {
        return Ok(Some(Outcome::Done(Formula::False)));
    }
    let system = read(formula, count);
    if !system.is_complete || eliminated.iter().any(|&variable| variable >= count) {
        return Ok(None);
    }
    let work = Work::new(run, limits);
    settle(project(&system, eliminated, &work)).map(Some)
}

fn project(system: &LinearSystem, eliminated: &[usize], work: &Work<'_>) -> Result<Formula, Stop> {
    let mentions = |form: &LinearForm| {
        eliminated
            .iter()
            .any(|&variable| !form.coefficients[variable].is_zero())
    };
    // Conditions `!= 0` on the variables that stay are untouched.
    let mut kept = Vec::new();
    let mut split = Vec::new();
    for form in &system.nonzero {
        if mentions(form) {
            split.push(form.clone());
        } else {
            kept.push(condition(form, SignSet::NONZERO, work.run())?);
        }
    }
    if split.len() >= 64 || (1u64 << split.len()) > work.limits().projection_rows {
        return Err(Stop::Limit(Limit::ProjectionRows));
    }
    let mut cases = Vec::new();
    for choice in 0..1u64 << split.len() {
        let mut constraints = system.constraints.clone();
        for (index, form) in split.iter().enumerate() {
            constraints.push(LinearConstraint {
                form: if (choice >> index) & 1 == 0 {
                    form.clone()
                } else {
                    form.negate()
                },
                relation: LinearRelation::Positive,
            });
        }
        let projected = project_constraints(system.count, constraints, eliminated, work)?;
        let mut parts = kept.clone();
        for constraint in &projected {
            let signs = match constraint.relation {
                LinearRelation::NonNegative => SignSet::NONNEGATIVE,
                LinearRelation::Positive => SignSet::POSITIVE,
                LinearRelation::Zero => SignSet::ZERO,
            };
            parts.push(condition(&constraint.form, signs, work.run())?);
        }
        cases.push(Formula::all(parts));
    }
    Ok(Formula::any(cases))
}

fn project_constraints(
    count: usize,
    constraints: Vec<LinearConstraint>,
    eliminated: &[usize],
    work: &Work<'_>,
) -> Result<Vec<LinearConstraint>, Stop> {
    let run = work.run();
    let mut rows = constraints;
    let mut left: Vec<usize> = eliminated.to_vec();
    while !left.is_empty() {
        // The variable whose elimination leaves the fewest conditions.
        let mut best: Option<(usize, usize)> = None;
        for (place, &variable) in left.iter().enumerate() {
            let cost = cost_of(&rows, variable);
            if best.is_none_or(|(least, _)| cost < least) {
                best = Some((cost, place));
            }
        }
        let Some((cost, place)) = best else { break };
        if cost as u64 > work.limits().projection_rows {
            return Err(Stop::Limit(Limit::ProjectionRows));
        }
        let variable = left.swap_remove(place);
        rows = eliminate(rows, variable, run)?;
        if !remove_redundant(count, &mut rows, work)? {
            // Contradictory: one false condition says so.
            return Ok(vec![LinearConstraint {
                form: LinearForm::zero(count),
                relation: LinearRelation::Positive,
            }]);
        }
    }
    Ok(rows)
}

fn cost_of(rows: &[LinearConstraint], variable: usize) -> usize {
    let (mut lower, mut upper, mut free) = (0usize, 0usize, 0usize);
    for row in rows {
        match row.form.coefficients[variable].signum() {
            0 => free += 1,
            _ if row.relation == LinearRelation::Zero => return rows.len() - 1,
            sign if sign > 0 => lower += 1,
            _ => upper += 1,
        }
    }
    free + lower.saturating_mul(upper)
}

fn eliminate(
    rows: Vec<LinearConstraint>,
    variable: usize,
    run: &Run,
) -> Result<Vec<LinearConstraint>, Stop> {
    let equation = rows.iter().position(|row| {
        row.relation == LinearRelation::Zero && !row.form.coefficients[variable].is_zero()
    });
    let mut result = Vec::new();
    if let Some(equation) = equation {
        let pivot = rows[equation].form.clone();
        let inverse = pivot.coefficients[variable].reciprocal()?;
        for (index, row) in rows.iter().enumerate() {
            if index == equation {
                continue;
            }
            let factor = row.form.coefficients[variable]
                .multiply(&inverse, run)?
                .negate();
            result.push(LinearConstraint {
                form: row.form.add_scaled(&factor, &pivot, run)?,
                relation: row.relation,
            });
        }
        return Ok(result);
    }
    let (mut lower, mut upper) = (Vec::new(), Vec::new());
    for row in rows {
        match row.form.coefficients[variable].signum() {
            0 => result.push(row),
            sign if sign > 0 => lower.push(row),
            _ => upper.push(row),
        }
    }
    for low in &lower {
        for high in &upper {
            run.check()?;
            // Scale to coefficients 1 and -1 and add.
            let low_form = low
                .form
                .scale(&low.form.coefficients[variable].reciprocal()?, run)?;
            let factor = high.form.coefficients[variable].reciprocal()?.negate();
            let strict = low.relation == LinearRelation::Positive
                || high.relation == LinearRelation::Positive;
            result.push(LinearConstraint {
                form: low_form.add_scaled(&factor, &high.form, run)?,
                relation: if strict {
                    LinearRelation::Positive
                } else {
                    LinearRelation::NonNegative
                },
            });
        }
    }
    Ok(result)
}

/// Drops conditions that follow from the others. `false` when the conditions
/// contradict each other.
fn remove_redundant(
    count: usize,
    rows: &mut Vec<LinearConstraint>,
    work: &Work<'_>,
) -> Result<bool, Stop> {
    if matches!(
        simplex::solve(count, rows, work)?,
        SimplexAnswer::Impossible(_)
    ) {
        return Ok(false);
    }
    let mut index = 0;
    while index < rows.len() {
        let row = rows[index].clone();
        if row.form.is_constant() {
            rows.remove(index);
            continue;
        }
        let opposite = match row.relation {
            LinearRelation::NonNegative => LinearRelation::Positive,
            LinearRelation::Positive => LinearRelation::NonNegative,
            LinearRelation::Zero => {
                index += 1;
                continue;
            }
        };
        rows[index] = LinearConstraint {
            form: row.form.negate(),
            relation: opposite,
        };
        match simplex::solve(count, rows, work)? {
            SimplexAnswer::Impossible(_) => {
                rows.remove(index);
            }
            SimplexAnswer::Possible(_) => {
                rows[index] = row;
                index += 1;
            }
        }
    }
    Ok(true)
}

/// The condition that the sign of a form lies in `signs`, with denominators
/// cleared by a positive factor.
pub(crate) fn condition(form: &LinearForm, signs: SignSet, run: &Run) -> Result<Formula, Stop> {
    let count = form.coefficients.len();
    let mut common = form.constant.denominator().clone();
    for coefficient in &form.coefficients {
        let denominator = coefficient.denominator();
        let shared = common.gcd(denominator, run)?;
        common = common
            .divide_floor(&shared, run)?
            .0
            .multiply(denominator, run)?;
    }
    let cleared = |value: &Rational| -> Result<Integer, Stop> {
        let (factor, _) = common.divide_floor(value.denominator(), run)?;
        Ok(value.numerator().multiply(&factor, run)?)
    };
    let mut terms = vec![(Monomial::one(count), cleared(&form.constant)?)];
    for (index, coefficient) in form.coefficients.iter().enumerate() {
        terms.push((
            Monomial::one(count).with_exponent(index, 1),
            cleared(coefficient)?,
        ));
    }
    let p = Polynomial::new(count, ORDER, terms)?;
    Ok(Formula::sign(&p, signs, run)?)
}
