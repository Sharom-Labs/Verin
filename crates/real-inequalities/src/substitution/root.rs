//! Roots `(a + b √c) / d` with polynomial parts, and the sign of a polynomial
//! there as a formula without the square root.

use verin_arithmetic::Integer;

use crate::counted::multiply;
use crate::formula::Formula;
use crate::limits::{Stop, Work};
use crate::polynomial::{self, Polynomial};
use crate::sign_set::SignSet;

/// `(rational + radical * √radicand) / denominator`, used only where
/// `radicand >= 0` and `denominator != 0`.
#[derive(Clone, Debug)]
pub(super) struct RootExpression {
    rational: Polynomial,
    radical: Polynomial,
    radicand: Polynomial,
    denominator: Polynomial,
}

impl RootExpression {
    /// The roots in `x_variable` of a polynomial of degree one or two in it,
    /// each with the conditions under which the formula gives one.
    pub(super) fn roots(
        p: &Polynomial,
        variable: usize,
        work: &Work<'_>,
    ) -> Result<Vec<(Vec<Formula>, RootExpression)>, Stop> {
        let count = p.variable_count();
        let coefficients = polynomial::coefficients_in(p, variable)?;
        let zero = polynomial::zero(count);
        let constant = coefficients.first().unwrap_or(&zero);
        let linear = coefficients.get(1).unwrap_or(&zero);
        let quadratic = coefficients.get(2).unwrap_or(&zero);
        let mut roots = Vec::new();
        // a = 0 and b != 0: the root -c / b.
        let guards = vec![
            Formula::sign(quadratic, SignSet::ZERO, work.run())?,
            Formula::sign(linear, SignSet::NONZERO, work.run())?,
        ];
        if !guards.contains(&Formula::False) {
            roots.push((
                guards,
                RootExpression {
                    rational: constant.negate(),
                    radical: zero.clone(),
                    radicand: zero.clone(),
                    denominator: linear.clone(),
                },
            ));
        }
        // a != 0 and b^2 - 4 a c >= 0: the roots (-b ± √(b^2 - 4 a c)) / (2 a).
        let product = multiply(quadratic, constant, work)?;
        let discriminant = multiply(linear, linear, work)?.subtract(&polynomial::scale(
            &product,
            &Integer::from_i64(4),
            work.run(),
        )?)?;
        let guards = vec![
            Formula::sign(quadratic, SignSet::NONZERO, work.run())?,
            Formula::sign(&discriminant, SignSet::NONNEGATIVE, work.run())?,
        ];
        if !guards.contains(&Formula::False) {
            let denominator = polynomial::scale(quadratic, &Integer::from_i64(2), work.run())?;
            for sign in [-1, 1] {
                roots.push((
                    guards.clone(),
                    RootExpression {
                        rational: linear.negate(),
                        radical: polynomial::constant(count, Integer::from_i64(sign)),
                        radicand: discriminant.clone(),
                        denominator: denominator.clone(),
                    },
                ));
            }
        }
        Ok(roots)
    }

    /// The condition that the sign of `p` at this root lies in `signs`.
    pub(super) fn condition(
        &self,
        p: &Polynomial,
        signs: SignSet,
        variable: usize,
        work: &Work<'_>,
    ) -> Result<Formula, Stop> {
        if signs == SignSet::ALL || signs == SignSet::NONE {
            return Ok(Formula::from_bool(signs == SignSet::ALL));
        }
        let (rational, radical) = self.evaluate(p, variable, work)?;
        if radical.is_zero() || self.radicand.is_zero() {
            return Ok(Formula::sign(&rational, signs, work.run())?);
        }
        // norm = u^2 - v^2 c for the value u + v √c.
        let norm = multiply(&rational, &rational, work)?.subtract(&multiply(
            &multiply(&radical, &radical, work)?,
            &self.radicand,
            work,
        )?)?;
        let parts = Parts {
            rational,
            radical,
            norm,
        };
        if signs == SignSet::ZERO {
            return parts.is_zero(work);
        }
        if signs == SignSet::NONZERO {
            return Ok(parts.is_zero(work)?.negate());
        }
        let zero = signs.contains(0);
        if signs.contains(-1) {
            parts.is_negative(zero, work)
        } else if signs.contains(1) {
            parts.negated().is_negative(zero, work)
        } else {
            Ok(Formula::False)
        }
    }

    /// `(u, v)` such that `u + v √radicand` is a positive multiple of the
    /// value of `p` at the root.
    fn evaluate(
        &self,
        p: &Polynomial,
        variable: usize,
        work: &Work<'_>,
    ) -> Result<(Polynomial, Polynomial), Stop> {
        let coefficients = polynomial::coefficients_in(p, variable)?;
        let count = p.variable_count();
        let Some((last, rest)) = coefficients.split_last() else {
            return Ok((polynomial::zero(count), polynomial::zero(count)));
        };
        let mut rational = last.clone();
        let mut radical = polynomial::zero(count);
        let mut power = polynomial::one(count);
        for coefficient in rest.iter().rev() {
            power = multiply(&power, &self.denominator, work)?;
            // (u + v √c)(a + b √c) = (u a + v b c) + (u b + v a) √c.
            let new_rational = multiply(&rational, &self.rational, work)?
                .add(&multiply(
                    &multiply(&radical, &self.radical, work)?,
                    &self.radicand,
                    work,
                )?)?
                .add(&multiply(coefficient, &power, work)?)?;
            radical = multiply(&rational, &self.radical, work)?.add(&multiply(
                &radical,
                &self.rational,
                work,
            )?)?;
            rational = new_rational;
        }
        // The value was multiplied by denominator^degree; make that a square.
        if rest.len() % 2 == 1 {
            rational = multiply(&rational, &self.denominator, work)?;
            radical = multiply(&radical, &self.denominator, work)?;
        }
        Ok((rational, radical))
    }
}

/// The value `u + v √c` with `c >= 0`, and `norm = u^2 - v^2 c`.
struct Parts {
    rational: Polynomial,
    radical: Polynomial,
    norm: Polynomial,
}

impl Parts {
    fn negated(&self) -> Parts {
        Parts {
            rational: self.rational.negate(),
            radical: self.radical.negate(),
            norm: self.norm.clone(),
        }
    }

    /// `u v <= 0` and `u^2 = v^2 c`.
    fn is_zero(&self, work: &Work<'_>) -> Result<Formula, Stop> {
        let product = multiply(&self.rational, &self.radical, work)?;
        Ok(Formula::all(vec![
            Formula::sign(&product, SignSet::NONPOSITIVE, work.run())?,
            Formula::sign(&self.norm, SignSet::ZERO, work.run())?,
        ]))
    }

    /// Negative, or zero when `or_zero`:
    /// `(u < 0 and norm > 0) or (v <= 0 and (u < 0 or norm < 0))`, and
    /// `(u <= 0 and norm >= 0) or (v <= 0 and norm <= 0)`.
    fn is_negative(&self, or_zero: bool, work: &Work<'_>) -> Result<Formula, Stop> {
        let sign = |p: &Polynomial, signs: SignSet| Formula::sign(p, signs, work.run());
        if or_zero {
            return Ok(Formula::any(vec![
                Formula::all(vec![
                    sign(&self.rational, SignSet::NONPOSITIVE)?,
                    sign(&self.norm, SignSet::NONNEGATIVE)?,
                ]),
                Formula::all(vec![
                    sign(&self.radical, SignSet::NONPOSITIVE)?,
                    sign(&self.norm, SignSet::NONPOSITIVE)?,
                ]),
            ]));
        }
        Ok(Formula::any(vec![
            Formula::all(vec![
                sign(&self.rational, SignSet::NEGATIVE)?,
                sign(&self.norm, SignSet::POSITIVE)?,
            ]),
            Formula::all(vec![
                sign(&self.radical, SignSet::NONPOSITIVE)?,
                Formula::any(vec![
                    sign(&self.rational, SignSet::NEGATIVE)?,
                    sign(&self.norm, SignSet::NEGATIVE)?,
                ]),
            ]),
        ]))
    }
}
