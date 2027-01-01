//! Multipliers that refute a system of linear inequalities.

use verin_arithmetic::Rational;
use verin_execution::{Interrupt, Run};

use super::form::LinearForm;

/// The relation of a linear form to zero in a normalized constraint.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LinearRelation {
    /// `form >= 0`.
    NonNegative,
    /// `form > 0`.
    Positive,
    /// `form = 0`.
    Zero,
}

/// A linear form with its relation to zero.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LinearConstraint {
    pub(crate) form: LinearForm,
    pub(crate) relation: LinearRelation,
}

impl LinearConstraint {
    pub(crate) fn holds_at(&self, point: &[Rational], run: &Run) -> Result<bool, Interrupt> {
        let sign = self.form.evaluate(point, run)?.signum();
        Ok(match self.relation {
            LinearRelation::NonNegative => sign >= 0,
            LinearRelation::Positive => sign > 0,
            LinearRelation::Zero => sign == 0,
        })
    }
}

/// Multipliers, one for each constraint: nonnegative for an inequality, of
/// any sign for an equation. The sum of the multiplied forms is a constant
/// that is negative, or zero while a strict inequality takes part, so no
/// point satisfies all constraints.
///
/// In Lean this is what `linarith` checks: `Finset.sum_nonneg` (or
/// `Finset.sum_pos'`) on the products, then `ring_nf` and `norm_num`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FarkasCertificate {
    pub(crate) multipliers: Vec<Rational>,
}

impl FarkasCertificate {
    pub fn multipliers(&self) -> &[Rational] {
        &self.multipliers
    }

    /// Whether the multipliers refute `constraints`. Uses nothing from the
    /// search: one sum of multiplied forms.
    pub(crate) fn check(
        &self,
        constraints: &[LinearConstraint],
        run: &Run,
    ) -> Result<bool, Interrupt> {
        if constraints.len() != self.multipliers.len() || constraints.is_empty() {
            return Ok(false);
        }
        let mut sum = LinearForm::zero(constraints[0].form.coefficients.len());
        let mut strict = false;
        for (constraint, multiplier) in constraints.iter().zip(&self.multipliers) {
            run.check()?;
            if constraint.form.coefficients.len() != sum.coefficients.len() {
                return Ok(false);
            }
            if constraint.relation != LinearRelation::Zero && multiplier.signum() < 0 {
                return Ok(false);
            }
            strict |= constraint.relation == LinearRelation::Positive && multiplier.signum() > 0;
            sum = sum.add_scaled(multiplier, &constraint.form, run)?;
        }
        let sign = sum.constant.signum();
        Ok(sum.is_constant() && (sign < 0 || (sign == 0 && strict)))
    }
}
