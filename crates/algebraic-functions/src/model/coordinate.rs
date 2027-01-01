//! The change of coordinate `x = a + 1/t`.

use verin_arithmetic::Rational;

use crate::error::Result;
use crate::field::{Field, RationalField};
use crate::fraction::Fraction;
use crate::polynomial::{self, Polynomial};

/// `t^(deg p) p(a + 1/t)`.
pub(super) fn reversed_at<K: Field>(
    k: &K,
    p: &Polynomial<K::Element>,
    a: &K::Element,
) -> Result<Polynomial<K::Element>> {
    let shifted = polynomial::compose(k, p, &Polynomial::new(k, vec![a.clone(), k.one()]))?;
    let mut coefficients = shifted.coefficients().to_vec();
    coefficients.reverse();
    Ok(Polynomial::new(k, coefficients))
}

/// `c(a + 1/t)`.
pub(super) fn in_new<K: Field>(
    k: &K,
    c: &Fraction<K::Element>,
    a: &K::Element,
) -> Result<Fraction<K::Element>> {
    let t = Polynomial::monomial(k, k.one(), 1);
    let raised = polynomial::power(k, &t, c.denominator().degree_or_zero())?;
    let lowered = polynomial::power(k, &t, c.numerator().degree_or_zero())?;
    Fraction::new(
        k,
        polynomial::multiply(k, &reversed_at(k, c.numerator(), a)?, &raised)?,
        polynomial::multiply(k, &reversed_at(k, c.denominator(), a)?, &lowered)?,
    )
}

/// A polynomial in the curve's coordinate as a function of `x`:
/// `p(1/(x − a)) = p̂(x − a)/(x − a)^(deg p)` with the coefficients reversed.
pub(super) fn in_original<K: Field>(
    k: &K,
    p: &Polynomial<K::Element>,
    center: Option<&K::Element>,
) -> Result<Fraction<K::Element>> {
    let Some(a) = center else {
        return Ok(Fraction::from_polynomial(k, p.clone()));
    };
    let line = Polynomial::new(k, vec![k.negate(a)?, k.one()]);
    let mut coefficients = p.coefficients().to_vec();
    coefficients.reverse();
    let above = polynomial::compose(k, &Polynomial::new(k, coefficients), &line)?;
    let below = polynomial::power(k, &line, p.degree_or_zero())?;
    Fraction::new(k, above, below)
}

/// The sequence 0, 1, −1, 2, … in which centers are tried.
pub(super) fn next_candidate(candidate: i64) -> i64 {
    if candidate > 0 {
        -candidate
    } else {
        1 - candidate
    }
}

/// Whether `c` has no pole at `point`.
pub(super) fn is_regular_at(
    k: &RationalField<'_>,
    c: &Fraction<Rational>,
    point: &Rational,
) -> Result<bool> {
    Ok(!polynomial::evaluate(k, c.denominator(), point)?.is_zero())
}
