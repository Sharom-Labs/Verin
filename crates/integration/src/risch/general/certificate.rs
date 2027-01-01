//! Certificates: identities in the field of the tower, multiplied out
//! without any use of how they were found. Only the derivation and the
//! arithmetic of fractions are trusted.
//!
//! To finish such a proof in Lean one needs, for each generator, the
//! derivative of its function (`Real.hasDerivAt_exp`, `Real.hasDerivAt_log`,
//! `Real.hasDerivAt_arctan`, `Real.hasDerivAt_tan`), the chain, product, and
//! quotient rules of `HasDerivAt`, and then `field_simp` and `ring` for the
//! identity itself.
use super::reduce::Answer;
use super::*;
use crate::field::ExtensionField;
use crate::rational::LogarithmTerm;

/// `Σ weightsᵢ vᵢ = Σ e Dp/p`, the sum over `(axis, p, e)` with `p` a
/// polynomial in the generator `axis`.
pub(super) struct LogarithmicDerivative<E> {
    pub(super) weights: Vec<Rational>,
    pub(super) factors: Vec<(usize, Polynomial<E>, Rational)>,
}

impl<C: Scalars> Tower<'_, C> {
    /// Multiplies a logarithmic derivative out.
    pub(super) fn confirms(
        &self,
        values: &[C::Element],
        found: &LogarithmicDerivative<C::Element>,
    ) -> Result<bool, Error> {
        let k = self.field;
        let constants = k.real_field();
        let number = |c: &Rational| k.embed_constant(&constants.rational_constant(c));
        let mut sum = k.zero();
        for (value, weight) in values.iter().zip(&found.weights) {
            sum = k.add(&sum, &k.multiply(value, &number(weight))?)?;
        }
        for (axis, factor, exponent) in &found.factors {
            let derivative = self.derive_polynomial(*axis, factor)?;
            let quotient = self.quotient(*axis, &derivative, factor)?;
            sum = k.subtract(&sum, &k.multiply(&quotient, &number(exponent))?)?;
        }
        Ok(k.is_zero(&sum))
    }
}

/// Whether the derivative of an answer is `f`.
pub(super) fn confirms_answer(
    tower: &Tower<'_, K<'_, '_>>,
    f: &F,
    answer: &Answer,
) -> Result<bool, Error> {
    let k = tower.field;
    let mut rest = k.subtract(f, &tower.derive(&answer.exact)?)?;
    for (axis, term) in &answer.logarithms {
        rest = k.subtract(&rest, &logarithm(tower, *axis, term)?)?;
    }
    for (axis, c) in &answer.tangents {
        // D log(t² + 1) = 2η t.
        let twice = k.multiply(&tower.generators[*axis].rate, &k.integer(2)?)?;
        let slope = k.multiply(&twice, &k.parameter(*axis)?)?;
        if !tower.letters.is_constant(c) {
            return Ok(false);
        }
        rest = k.subtract(&rest, &k.multiply(c, &slope)?)?;
    }
    for term in &answer.functions {
        let Some(derivative) = term.checked_derivative(tower)? else {
            return Ok(false);
        };
        rest = k.subtract(&rest, &derivative)?;
    }
    Ok(k.is_zero(&rest))
}

/// The derivative `Σ α Ds(α)/s(α)` of `Σ α log(s(α))` over the roots of the
/// residue polynomial, which must have constant coefficients.
fn logarithm(
    tower: &Tower<'_, K<'_, '_>>,
    axis: usize,
    term: &LogarithmTerm<F>,
) -> Result<F, Error> {
    let k = tower.field;
    if !term
        .q
        .coefficients()
        .iter()
        .all(|c| tower.letters.is_constant(c))
    {
        return Err(crate::internal("a residue is not constant"));
    }
    // s as an element of K(t)[α]/(q), with all generators in the field.
    let extension = ExtensionField::new(k, &term.q)?;
    let t = extension.embed(&k.parameter(axis)?);
    let s = evaluate(&extension, &term.s, &t)?;
    let derivative = p::map(k, k, &s, |c| tower.derive(c))?;
    let alpha = extension.generator()?;
    let value = extension.multiply(&alpha, &extension.divide(&derivative, &s)?)?;
    reduce::trace(k, &term.q, &value)
}
