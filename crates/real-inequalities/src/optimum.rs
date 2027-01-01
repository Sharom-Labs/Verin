//! The least and the greatest value of a polynomial or rational function
//! where a condition holds.

use verin_arithmetic::Integer;
use verin_execution::Run;
use verin_polynomials::{Monomial, PolynomialError};

use crate::counted;
use crate::decide::{self, Existence, Outcome, settle};
use crate::decomposition::{FreeCell, Place, Quantifier};
use crate::elimination::{QuantifiedFormula, Visit, cells_of_one};
use crate::formula::Formula;
use crate::limits::{Limit, Limits, Stop, Work};
use crate::linear::{self, LinearBound, LinearForm, LinearInfimum, LinearRay};
use crate::point::Coordinate;
use crate::polynomial::{self, ORDER, Polynomial};
use crate::sign_set::SignSet;
use crate::witness::{Refutation, Witness};

/// Which end of the values is wanted.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Goal {
    Least,
    Greatest,
}

/// The objective `numerator / denominator`, a function where the denominator
/// isn't zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Objective {
    pub numerator: Polynomial,
    pub denominator: Polynomial,
}

/// The end of the values of an objective.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Optimum {
    /// Nothing satisfies the condition where the objective is defined.
    Empty(Refutation),
    /// The values go beyond every bound. For a linear problem with a
    /// direction along which they do.
    Unbounded(Option<LinearRay>),
    Value(Box<OptimalValue>),
}

/// An infimum or a supremum.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptimalValue {
    /// The value; an algebraic one is a root of a polynomial in `x_0` alone.
    pub value: Coordinate,
    /// Where it is taken, and `None` when it is only approached. The point
    /// has the variables of the problem and, last, the value itself.
    pub attained_at: Option<Witness>,
    pub bound: BoundReason,
}

/// Why no value lies beyond the end found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BoundReason {
    /// Multipliers; for the greatest value they bound the negated objective.
    Linear(LinearBound),
    /// The refutation of "the condition holds and the value lies beyond", the
    /// formula of [`beyond`].
    Refuted(Refutation),
}

/// The least or greatest value of `objective` where `condition` holds and the
/// denominator isn't zero.
///
/// That the end is a bound, and that it is taken, are certified. That a value
/// not taken is approached rests on the decomposition, except for linear
/// problems.
pub fn optimize(
    objective: &Objective,
    condition: &Formula,
    count: usize,
    goal: Goal,
    limits: &Limits,
    run: &Run,
) -> Result<Outcome<Optimum>, PolynomialError> {
    decide::check_ring(condition, count)?;
    check_objective(objective, count)?;
    let objective = Objective {
        numerator: objective.numerator.with_order(ORDER),
        denominator: objective.denominator.with_order(ORDER),
    };
    settle(search(
        &objective,
        condition,
        count,
        goal,
        &Work::new(run, limits),
    ))
}

fn check_objective(objective: &Objective, count: usize) -> Result<(), PolynomialError> {
    if objective.numerator.variable_count() != count
        || objective.denominator.variable_count() != count
    {
        return Err(PolynomialError::DifferentRings);
    }
    if objective.denominator.is_zero() {
        return Err(PolynomialError::DivisionByZero);
    }
    Ok(())
}

fn search(
    objective: &Objective,
    condition: &Formula,
    count: usize,
    goal: Goal,
    work: &Work<'_>,
) -> Result<Optimum, Stop> {
    let run = work.run();
    // The objective is counted as a part of a question.
    let sizes = [&objective.numerator, &objective.denominator];
    for p in sizes {
        counted::count_question(&Formula::sign(p, SignSet::POSITIVE, run)?, work)?;
    }
    let defined = Formula::all(vec![
        condition.clone(),
        Formula::sign(&objective.denominator, SignSet::NONZERO, run)?,
    ]);
    if let Existence::Impossible(refutation) = decide::exists(&defined, count, work)? {
        return Ok(Optimum::Empty(refutation));
    }
    if let Some(optimum) = linear_optimum(objective, &defined, count, goal, work)? {
        return Ok(optimum);
    }
    // t = numerator / denominator, with t the last of count + 1 variables.
    let names: Vec<usize> = (0..count).collect();
    let lifted = defined.rename(&names, count + 1, run)?;
    let difference = value_difference(objective, count, run)?;
    let graph = Formula::all(vec![
        lifted.clone(),
        Formula::sign(&difference, SignSet::ZERO, run)?,
    ]);
    let problem = QuantifiedFormula {
        variable_count: count + 1,
        prefix: names.iter().map(|&v| (Quantifier::Exists, v)).collect(),
        formula: graph.clone(),
    };
    let visit = match goal {
        Goal::Least => Visit::FromBelow,
        Goal::Greatest => Visit::FromAbove,
    };
    let cells = cells_of_one(&problem, count, visit, work)?;
    let Some(cell) = cells.iter().find(|cell| cell.holds) else {
        // The values are not empty, as shown above.
        return Err(Stop::Limit(Limit::CertificateRejected));
    };
    let Some((value, attained)) = end_of(cell, goal) else {
        return Ok(Optimum::Unbounded(None));
    };
    let own = work.fresh();
    let at_value = value_condition(&value, count, run)?;
    let attained_at = if attained {
        let there = Formula::all(vec![graph, at_value]);
        match decide::exists(&there, count + 1, &own)? {
            Existence::Possible(witness) => Some(witness),
            Existence::Impossible(_) => return Err(Stop::Limit(Limit::CertificateRejected)),
        }
    } else {
        None
    };
    let own = work.fresh();
    let beyond = beyond_formula(objective, &defined, &value, count, goal, &own)?;
    match decide::exists(&beyond, count + 1, &own)? {
        Existence::Impossible(refutation) => Ok(Optimum::Value(Box::new(OptimalValue {
            value,
            attained_at,
            bound: BoundReason::Refuted(refutation),
        }))),
        Existence::Possible(_) => Err(Stop::Limit(Limit::CertificateRejected)),
    }
}

/// The wanted end of a cell of values, and whether it belongs to the cell.
fn end_of(cell: &FreeCell, goal: Goal) -> Option<(Coordinate, bool)> {
    match (cell.places.first()?, goal) {
        (Place::Section(value), _) => Some((value.clone(), true)),
        (Place::Sector(lower, _), Goal::Least) => lower.clone().map(|value| (value, false)),
        (Place::Sector(_, upper), Goal::Greatest) => upper.clone().map(|value| (value, false)),
    }
}

/// `t * denominator - numerator` in `count + 1` variables, `t` the last.
fn value_difference(objective: &Objective, count: usize, run: &Run) -> Result<Polynomial, Stop> {
    let names: Vec<usize> = (0..count).collect();
    let numerator = polynomial::rename(&objective.numerator, &names, count + 1)?;
    let denominator = polynomial::rename(&objective.denominator, &names, count + 1)?;
    let t = Monomial::one(count + 1).with_exponent(count, 1);
    Ok(denominator
        .multiply_by_term(&t, &Integer::ONE, run)?
        .subtract(&numerator)?)
}

/// The condition that the last variable is `value`.
fn value_condition(value: &Coordinate, count: usize, run: &Run) -> Result<Formula, Stop> {
    let bound = |rational: &verin_arithmetic::Rational, signs: SignSet| -> Result<Formula, Stop> {
        // denominator * t - numerator
        let p = Polynomial::new(
            count + 1,
            ORDER,
            vec![
                (
                    Monomial::one(count + 1).with_exponent(count, 1),
                    rational.denominator().clone(),
                ),
                (Monomial::one(count + 1), rational.numerator().negate()),
            ],
        )?;
        Ok(Formula::sign(&p, signs, run)?)
    };
    match value {
        Coordinate::Rational(rational) => bound(rational, SignSet::ZERO),
        Coordinate::Algebraic(found) => {
            // The polynomial is in the first of some other number of
            // variables; only that one occurs.
            let mut names = vec![0; found.polynomial().variable_count()];
            names[0] = count;
            let p = polynomial::rename(found.polynomial(), &names, count + 1)?;
            Ok(Formula::all(vec![
                Formula::sign(&p, SignSet::ZERO, run)?,
                bound(found.lower(), SignSet::POSITIVE)?,
                bound(found.upper(), SignSet::NEGATIVE)?,
            ]))
        }
    }
}

/// "The condition holds, and the objective lies beyond `value`", in
/// `count + 1` variables with the last equal to `value`. Its refutation in a
/// [`BoundReason`] can be checked against this formula.
pub fn beyond(
    objective: &Objective,
    condition: &Formula,
    value: &Coordinate,
    count: usize,
    goal: Goal,
    run: &Run,
) -> Result<Formula, PolynomialError> {
    decide::check_ring(condition, count)?;
    check_objective(objective, count)?;
    let build = || -> Result<Formula, Stop> {
        let objective = &Objective {
            numerator: objective.numerator.with_order(ORDER),
            denominator: objective.denominator.with_order(ORDER),
        };
        let defined = Formula::all(vec![
            condition.clone(),
            Formula::sign(&objective.denominator, SignSet::NONZERO, run)?,
        ]);
        beyond_formula(
            objective,
            &defined,
            value,
            count,
            goal,
            &Work::new(run, &Limits::default()),
        )
    };
    match build() {
        Ok(formula) => Ok(formula),
        Err(Stop::Error(error)) => Err(error),
        Err(Stop::Limit(_)) => Err(PolynomialError::Undecided),
    }
}

fn beyond_formula(
    objective: &Objective,
    defined: &Formula,
    value: &Coordinate,
    count: usize,
    goal: Goal,
    work: &Work<'_>,
) -> Result<Formula, Stop> {
    let run = work.run();
    let names: Vec<usize> = (0..count).collect();
    // (t q - p) q has the sign of t - p / q.
    let product = counted::multiply(
        &value_difference(objective, count, run)?,
        &polynomial::rename(&objective.denominator, &names, count + 1)?,
        work,
    )?;
    let signs = match goal {
        Goal::Least => SignSet::POSITIVE,
        Goal::Greatest => SignSet::NEGATIVE,
    };
    Ok(Formula::all(vec![
        defined.rename(&names, count + 1, run)?,
        Formula::sign(&product, signs, run)?,
        value_condition(value, count, run)?,
    ]))
}

/// A linear objective under linear conditions, by the simplex method.
fn linear_optimum(
    objective: &Objective,
    defined: &Formula,
    count: usize,
    goal: Goal,
    work: &Work<'_>,
) -> Result<Option<Optimum>, Stop> {
    let run = work.run();
    let Some(scale) = polynomial::constant_value(&objective.denominator) else {
        return Ok(None);
    };
    let Some(form) = LinearForm::read(&objective.numerator) else {
        return Ok(None);
    };
    let system = linear::read(defined, count);
    if !system.is_complete {
        return Ok(None);
    }
    let factor = verin_arithmetic::Rational::new(Integer::ONE, scale, run)?;
    let form = form.scale(&factor, run)?;
    let wanted = match goal {
        Goal::Least => form,
        Goal::Greatest => form.negate(),
    };
    let rejected = || Stop::Limit(Limit::CertificateRejected);
    match linear::minimize(&system, &wanted, work)? {
        None => Err(rejected()),
        Some(LinearInfimum::Unbounded(ray)) => {
            if !ray.check(&wanted, &system.constraints, run)? {
                return Err(rejected());
            }
            Ok(Some(Optimum::Unbounded(Some(ray))))
        }
        Some(LinearInfimum::Bounded(bound)) => {
            if !bound.check(&wanted, &system.constraints, run)? {
                return Err(rejected());
            }
            let value = match goal {
                Goal::Least => bound.value().clone(),
                Goal::Greatest => bound.value().negate(),
            };
            let value = Coordinate::Rational(value);
            // Taken exactly when the conditions allow the value.
            let names: Vec<usize> = (0..count).collect();
            let there = Formula::all(vec![
                defined.rename(&names, count + 1, run)?,
                Formula::sign(
                    &value_difference(objective, count, run)?,
                    SignSet::ZERO,
                    run,
                )?,
                value_condition(&value, count, run)?,
            ]);
            let attained_at = match decide::exists(&there, count + 1, work)? {
                Existence::Possible(witness) => Some(witness),
                Existence::Impossible(_) => None,
            };
            Ok(Some(Optimum::Value(Box::new(OptimalValue {
                value,
                attained_at,
                bound: BoundReason::Linear(bound),
            }))))
        }
    }
}
