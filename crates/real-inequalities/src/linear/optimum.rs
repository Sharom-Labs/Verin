//! The least value of a linear form where linear conditions hold.

use verin_arithmetic::Rational;
use verin_execution::Run;

use super::certificate::{LinearConstraint, LinearRelation};
use super::form::LinearForm;
use super::simplex::{self, ClosedOptimum};
use super::system::LinearSystem;
use crate::limits::{Stop, Work};

/// `objective = value + Σ multipliers[i] form_i`, with nonnegative multipliers
/// for inequalities `form_i >= 0` and `form_i > 0`, and any for equations: so
/// the objective is at least `value` wherever they hold.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinearBound {
    pub(crate) value: Rational,
    pub(crate) multipliers: Vec<Rational>,
}

/// A direction along which no condition is ever violated and the objective
/// falls without bound.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinearRay {
    pub(crate) direction: Vec<Rational>,
}

impl LinearBound {
    pub fn value(&self) -> &Rational {
        &self.value
    }

    pub fn multipliers(&self) -> &[Rational] {
        &self.multipliers
    }

    pub(crate) fn check(
        &self,
        objective: &LinearForm,
        constraints: &[LinearConstraint],
        run: &Run,
    ) -> Result<bool, Stop> {
        if constraints.len() != self.multipliers.len() {
            return Ok(false);
        }
        let mut sum = LinearForm::zero(objective.coefficients.len());
        sum.constant = self.value.clone();
        for (constraint, multiplier) in constraints.iter().zip(&self.multipliers) {
            if constraint.relation != LinearRelation::Zero && multiplier.signum() < 0 {
                return Ok(false);
            }
            sum = sum.add_scaled(multiplier, &constraint.form, run)?;
        }
        Ok(sum == *objective)
    }
}

impl LinearRay {
    pub fn direction(&self) -> &[Rational] {
        &self.direction
    }

    /// Together with one point where all conditions hold, this shows that the
    /// objective has no lower bound. A `!=` condition excludes at most one
    /// point of the ray, or its form is constant along it.
    pub(crate) fn check(
        &self,
        objective: &LinearForm,
        constraints: &[LinearConstraint],
        run: &Run,
    ) -> Result<bool, Stop> {
        for constraint in constraints {
            let sign = slope(&constraint.form, &self.direction, run)?;
            let allowed = match constraint.relation {
                LinearRelation::Zero => sign == 0,
                _ => sign >= 0,
            };
            if !allowed {
                return Ok(false);
            }
        }
        Ok(slope(objective, &self.direction, run)? < 0)
    }
}

/// The sign of the change of a form along a direction.
fn slope(form: &LinearForm, direction: &[Rational], run: &Run) -> Result<i32, Stop> {
    let mut linear = form.clone();
    linear.constant = Rational::ZERO;
    Ok(linear.evaluate(direction, run)?.signum())
}

pub(crate) enum LinearInfimum {
    Bounded(LinearBound),
    Unbounded(LinearRay),
}

/// The infimum of `objective` on a system known to have a solution. Strict
/// conditions and `!=` don't change it: the set is dense in the closed
/// polyhedron, whose infimum is found.
pub(crate) fn minimize(
    system: &LinearSystem,
    objective: &LinearForm,
    work: &Work<'_>,
) -> Result<Option<LinearInfimum>, Stop> {
    let run = work.run();
    let found = simplex::minimize_closed(system.count, &system.constraints, objective, work)?;
    Ok(match found {
        ClosedOptimum::Empty(_) => None,
        ClosedOptimum::Unbounded(direction) => {
            Some(LinearInfimum::Unbounded(LinearRay { direction }))
        }
        ClosedOptimum::Minimum(multipliers) => {
            let mut rest = objective.clone();
            for (constraint, multiplier) in system.constraints.iter().zip(&multipliers) {
                rest = rest.add_scaled(&multiplier.negate(), &constraint.form, run)?;
            }
            Some(LinearInfimum::Bounded(LinearBound {
                value: rest.constant,
                multipliers,
            }))
        }
    })
}
