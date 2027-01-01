//! Conditions on the letters, in their weakest form.
//!
//! A fraction of `ℚ(a, b, …)(x)` is kept with a monic denominator, which
//! hides what it needs: `1/(a x + 1)` is stored as `(1/a)/(x + 1/a)`, and it
//! is defined for `a = 0`. Written as `N/D` in lowest terms over
//! `ℤ[a, b, …][x]` it is undefined at a point of the letters exactly where
//! all coefficients of `D` vanish.

use verin_arithmetic::{Integer, Rational};
use verin_polynomials::MultivariateIntegerPolynomial as Integral;

use super::WithLetters;
use crate::algebra::Algebra;
use crate::error::Result;
use crate::field::{AlgebraicExtension, Field, ParameterField, ParameterFraction};
use crate::fraction::Fraction;
use crate::outcome::ElementaryIntegral;
use crate::polynomial::Polynomial;

/// At least one of the polynomials is not zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Condition {
    polynomials: Vec<Integral>,
}

impl Condition {
    pub(crate) fn nonzero(p: Integral) -> Self {
        Condition {
            polynomials: vec![p],
        }
    }

    /// Not empty. With one polynomial the condition says that it is not
    /// zero.
    pub fn polynomials(&self) -> &[Integral] {
        &self.polynomials
    }
}

/// The value of a polynomial without letters is never zero unless it is the
/// zero polynomial.
fn is_constant(p: &Integral) -> bool {
    p.total_degree().is_none_or(|degree| degree == 0)
}

/// Multiplied by a common denominator and divided by the common factor.
fn cleared(k: &ParameterField<'_>, values: &[&ParameterFraction]) -> Result<Vec<Integral>> {
    let run = k.run();
    let mut common = k.one().numerator().clone();
    for value in values {
        let (_, missing, _) = value.denominator().gcd(&common, run)?;
        common = common.multiply(&missing, run)?;
    }
    let mut result = Vec::with_capacity(values.len());
    let mut content = k.zero().numerator().clone();
    for value in values {
        let (_, scale, _) = common.gcd(value.denominator(), run)?;
        let entry = value.numerator().multiply(&scale, run)?;
        content = content.gcd(&entry, run)?.0;
        result.push(entry);
    }
    if content.is_zero() {
        return Ok(result);
    }
    for entry in &mut result {
        if !entry.is_zero() {
            *entry = entry.gcd(&content, run)?.1;
        }
    }
    Ok(result)
}

/// The coefficients of numerator and denominator in lowest terms over the
/// integer polynomials in the letters.
pub(super) fn primitive(
    k: &ParameterField<'_>,
    c: &Fraction<ParameterFraction>,
) -> Result<(Vec<Integral>, Vec<Integral>)> {
    let above = c.numerator().coefficients();
    let values: Vec<&ParameterFraction> =
        above.iter().chain(c.denominator().coefficients()).collect();
    let mut all = cleared(k, &values)?;
    let below = all.split_off(above.len());
    Ok((all, below))
}

/// What the integrand needs: its coefficients are defined, and no algebraic
/// function becomes zero.
pub(super) fn of_integrand(
    k: &ParameterField<'_>,
    integrand: &WithLetters,
) -> Result<Vec<Condition>> {
    let mut conditions = Vec::new();
    for extension in &integrand.extensions {
        let mut nonzero = Vec::new();
        for c in &extension.power {
            let (above, below) = primitive(k, c)?;
            nonzero.extend(above);
            conditions.push(Condition { polynomials: below });
        }
        conditions.push(Condition {
            polynomials: nonzero,
        });
    }
    for c in &integrand.coefficients {
        conditions.push(Condition {
            polynomials: primitive(k, c)?.1,
        });
    }
    Ok(conditions)
}

/// What the integral and the integrand need.
pub(super) fn of_integral<'r>(
    k: &ParameterField<'r>,
    integrand: &WithLetters,
    integral: &ElementaryIntegral<ParameterField<'r>>,
) -> Result<Vec<Condition>> {
    let mut conditions = of_integrand(k, integrand)?;
    for c in integral.algebraic.iter().chain([&integral.rational]) {
        conditions.push(Condition {
            polynomials: primitive(k, c)?.1,
        });
    }
    let constants = &integral.constants;
    // A root of the modulus stays finite where its leading coefficient,
    // denominators cleared, is not zero.
    let modulus: Vec<&ParameterFraction> = constants.modulus().coefficients().iter().collect();
    if let Some(lead) = cleared(k, &modulus)?.pop() {
        conditions.push(Condition::nonzero(lead));
    }
    let algebra = Algebra::new(k, &integrand.extensions)?
        .with_constants::<AlgebraicExtension<ParameterField<'r>>>(&|c: &Fraction<
            ParameterFraction,
        >| {
            constants.embed_fraction(c)
        })?;
    for term in &integral.logarithms {
        for c in term.coefficient.coefficients() {
            conditions.push(Condition::nonzero(c.denominator().clone()));
        }
        for c in &term.argument {
            if c.is_zero() {
                continue;
            }
            conditions.push(Condition {
                polynomials: norms(k, constants, c)?.1,
            });
        }
        // Nonzero coordinates are not enough where the curve falls apart:
        // `x + √(x² + a)` is zero for `a = 0` and `x < 0`. The norm is the
        // product of the values on all branches.
        let norm = algebra.norm(constants, &term.argument)?;
        conditions.push(Condition {
            polynomials: norms(k, constants, &norm)?.0,
        });
    }
    simplified(k, conditions)
}

/// The numerators of the norms of the coefficients, after clearing
/// denominators in the letters. A coefficient `c(s)` can only vanish at a
/// value where its norm does, whichever root `s` is.
fn norms<'r>(
    k: &ParameterField<'r>,
    constants: &AlgebraicExtension<ParameterField<'r>>,
    c: &Fraction<Polynomial<ParameterFraction>>,
) -> Result<(Vec<Integral>, Vec<Integral>)> {
    let parts = [c.numerator(), c.denominator()];
    let values: Vec<&ParameterFraction> = parts
        .iter()
        .flat_map(|p| p.coefficients())
        .flat_map(|entry| entry.coefficients())
        .collect();
    let mut entries = cleared(k, &values)?.into_iter();
    let one = k.one();
    let mut result = [Vec::new(), Vec::new()];
    for (part, norms) in parts.iter().zip(&mut result) {
        for entry in part.coefficients() {
            let mut coefficients = Vec::with_capacity(entry.coefficients().len());
            for p in entries.by_ref().take(entry.coefficients().len()) {
                coefficients.push(k.fraction(&p, one.denominator())?);
            }
            let norm = constants.norm(&Polynomial::new(k, coefficients))?;
            norms.push(norm.numerator().clone());
        }
    }
    let [above, below] = result;
    Ok((above, below))
}

/// The same conditions with irreducible polynomials, without those that
/// always hold and without repetitions.
pub(super) fn simplified(
    k: &ParameterField<'_>,
    conditions: Vec<Condition>,
) -> Result<Vec<Condition>> {
    let run = k.run();
    let mut single: Vec<Integral> = Vec::new();
    let mut several: Vec<Condition> = Vec::new();
    for condition in conditions {
        let mut polynomials = condition.polynomials;
        polynomials.retain(|p| !p.is_zero());
        if polynomials.iter().any(is_constant) {
            continue;
        }
        let Some((first, others)) = polynomials.split_first() else {
            continue;
        };
        let mut common = first.clone();
        for p in others {
            common = common.gcd(p, run)?.0;
        }
        if !is_constant(&common) {
            single.push(common.clone());
        }
        // Polynomials in one letter without a common factor have no common
        // root, and a single one is its own common factor.
        if others.is_empty() || k.letter_count() == 1 {
            continue;
        }
        let mut rest = Vec::with_capacity(polynomials.len());
        for p in &polynomials {
            rest.push(p.gcd(&common, run)?.1);
        }
        let rest = Condition { polynomials: rest };
        if !rest.polynomials.iter().any(is_constant) && !several.contains(&rest) {
            several.push(rest);
        }
    }
    let mut result: Vec<Condition> = k
        .irreducible_factors(&single)?
        .into_iter()
        .map(Condition::nonzero)
        .collect();
    result.extend(several);
    Ok(result)
}

/// The root of a linear polynomial in the only letter; `None` for another
/// degree.
pub(super) fn only_root(k: &ParameterField<'_>, p: &Integral) -> Result<Option<Rational>> {
    if p.total_degree() != Some(1) {
        return Ok(None);
    }
    let mut constant = Integer::ZERO;
    let mut slope = Integer::ZERO;
    for (monomial, c) in p.terms() {
        if monomial.total_degree() == 0 {
            constant = c.clone();
        } else {
            slope = c.clone();
        }
    }
    Ok(Some(Rational::new(constant.negate(), slope, k.run())?))
}
