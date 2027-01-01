//! The check of an integral by its derivative, in the field
//! `ℚ(s)(x)[y]/(yⁿ − f)` and the basis `1, y, …, yⁿ⁻¹`.
//!
//! It uses nothing of the algorithm: no integral basis, no change of
//! coordinate, no divisor. What it needs is rational function arithmetic
//! and `y′ = f′/(n f) · y`.

use verin_arithmetic::Rational;

use crate::error::{Error, Result};
use crate::field::{Field, NumberField, RationalField};
use crate::fraction::Fraction;
use crate::model::AlgebraicIntegrand;
use crate::outcome::ElementaryIntegral;
use crate::polynomial::Polynomial;

type Constant = Polynomial<Rational>;
/// The coefficients of the powers of `y`.
type Powers = Vec<Fraction<Constant>>;

/// Whether the derivative of `integral` is `integrand`, modulo `yⁿ = f`.
///
/// The identity is checked without inverses: with the algebraic part `v`,
/// the rational part `r`, and the logarithms `cᵢ log uᵢ`, it is
///
/// `Σᵢ cᵢ uᵢ′ Π_(k≠i) u_k = (integrand − r − v′) Π u_k`,
///
/// and no `uᵢ` is zero. Dividing by `Π u_k` needs that `yⁿ − f` is
/// irreducible, or that the `uᵢ` have no zeros on the component in question.
pub fn verify(
    rationals: RationalField<'_>,
    integrand: &AlgebraicIntegrand,
    integral: &ElementaryIntegral<'_>,
) -> Result<bool> {
    let k = &rationals;
    let constants = &integral.constants;
    let arithmetic = RootArithmetic {
        constants,
        radicand: embed(constants, &integrand.radicand)?,
        slope: embed(constants, &slope(k, integrand)?)?,
        degree: integrand.degree,
    };
    let mut left_over = arithmetic.zero();
    for (slot, c) in left_over.iter_mut().zip(&integrand.coefficients) {
        *slot = embed(constants, c)?;
    }
    let rational = embed(constants, &integral.rational.negate(k)?)?;
    left_over[0] = left_over[0].add(&rational, constants)?;
    let mut algebraic = arithmetic.zero();
    for (slot, c) in algebraic.iter_mut().zip(&integral.algebraic) {
        *slot = embed(constants, c)?;
    }
    let derivative = arithmetic.derivative(&algebraic)?;
    for (slot, c) in left_over.iter_mut().zip(&derivative) {
        *slot = slot.add(&c.negate(constants)?, constants)?;
    }
    // `sum / product` is the sum of the terms so far.
    let mut product = arithmetic.zero();
    product[0] = Fraction::from_polynomial(constants, Polynomial::one(constants));
    let mut sum = arithmetic.zero();
    for term in &integral.logarithms {
        let u = &term.argument;
        if u.len() != integrand.degree || u.iter().all(Fraction::is_zero) {
            return Ok(false);
        }
        let mut own = arithmetic.multiply(&arithmetic.derivative(u)?, &product)?;
        for entry in &mut own {
            *entry = entry.scale(&term.coefficient, constants)?;
        }
        sum = arithmetic.multiply(&sum, u)?;
        for (slot, entry) in sum.iter_mut().zip(&own) {
            *slot = slot.add(entry, constants)?;
        }
        product = arithmetic.multiply(&product, u)?;
    }
    Ok(sum == arithmetic.multiply(&left_over, &product)?)
}

/// `f′/(n f)`.
fn slope(k: &RationalField<'_>, integrand: &AlgebraicIntegrand) -> Result<Fraction<Rational>> {
    let degree = i64::try_from(integrand.degree)
        .map_err(|_| Error::InvalidInput("the index of a root is too large"))?;
    let f = &integrand.radicand;
    f.derivative(k)?
        .multiply(&f.inverse(k)?, k)?
        .scale(&k.inverse(&k.integer(degree)?)?, k)
}

fn embed(constants: &NumberField<'_>, c: &Fraction<Rational>) -> Result<Fraction<Constant>> {
    Fraction::new(
        constants,
        constants.embed_polynomial(c.numerator()),
        constants.embed_polynomial(c.denominator()),
    )
}

struct RootArithmetic<'a, 'r> {
    constants: &'a NumberField<'r>,
    radicand: Fraction<Constant>,
    slope: Fraction<Constant>,
    degree: usize,
}

impl RootArithmetic<'_, '_> {
    fn zero(&self) -> Powers {
        vec![Fraction::zero(self.constants); self.degree]
    }

    fn multiply(&self, a: &[Fraction<Constant>], b: &[Fraction<Constant>]) -> Result<Powers> {
        let k = self.constants;
        let mut result = self.zero();
        for (i, x) in a.iter().enumerate() {
            for (j, y) in b.iter().enumerate() {
                if x.is_zero() || y.is_zero() {
                    continue;
                }
                let mut term = x.multiply(y, k)?;
                if i + j >= self.degree {
                    term = term.multiply(&self.radicand, k)?;
                }
                let slot = &mut result[(i + j) % self.degree];
                *slot = slot.add(&term, k)?;
            }
        }
        Ok(result)
    }

    /// `(Σ aⱼ yʲ)′ = Σ (aⱼ′ + j f′/(n f) aⱼ) yʲ`.
    fn derivative(&self, a: &[Fraction<Constant>]) -> Result<Powers> {
        let k = self.constants;
        let mut result = Vec::with_capacity(a.len());
        for (j, c) in a.iter().enumerate() {
            let power = k.integer(
                i64::try_from(j).map_err(|_| Error::Internal("an exponent overflowed"))?,
            )?;
            let of_root = c.multiply(&self.slope, k)?.scale(&power, k)?;
            result.push(c.derivative(k)?.add(&of_root, k)?);
        }
        Ok(result)
    }
}
