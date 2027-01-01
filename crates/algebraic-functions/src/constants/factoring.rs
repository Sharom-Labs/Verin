//! Factoring over a number field by norms (Trager 1976).

use verin_arithmetic::Rational;
use verin_polynomials::RationalPolynomial;

use crate::error::{Error, Result};
use crate::field::{Field, NumberField, RationalField};
use crate::polynomial::{self, Polynomial};

/// A polynomial over a number field.
pub(super) type Over = Polynomial<Polynomial<Rational>>;

/// `g(z − c s)` with a square-free norm over ℚ, and that norm.
pub(super) struct Shifted {
    pub(super) shift: i64,
    pub(super) polynomial: Over,
    pub(super) norm: Polynomial<Rational>,
}

/// The distinct monic irreducible factors of positive degree of a nonzero
/// polynomial over ℚ.
pub(crate) fn factor_over_rationals(
    k: &RationalField<'_>,
    p: &Polynomial<Rational>,
) -> Result<Vec<Polynomial<Rational>>> {
    if p.is_zero() {
        return Err(Error::InvalidInput("zero has no factorization"));
    }
    let found = RationalPolynomial::new(p.coefficients().to_vec()).factor(k.run())?;
    Ok(found
        .factors
        .iter()
        .filter(|(factor, _)| factor.degree().unwrap_or(0) > 0)
        .map(|(factor, _)| Polynomial::new(k, factor.coefficients().to_vec()))
        .collect())
}

/// The monic irreducible factors over `field` of a square-free polynomial.
///
/// For `h(z) = g(z − c s)` with a square-free norm `N`, the irreducible
/// factors of `h` are the `gcd(h, Nᵢ)` for the irreducible factors `Nᵢ` of
/// `N` over ℚ, one for each. Only finitely many `c` give a norm with a
/// repeated factor.
pub fn factor_over(field: &NumberField<'_>, g: &Over) -> Result<Vec<Over>> {
    if g.is_constant() {
        return Ok(Vec::new());
    }
    if g.degree() == Some(1) {
        return Ok(vec![polynomial::monic(field, g)?]);
    }
    let shifted = with_square_free_norm(field, g)?;
    let norms = factor_over_rationals(field.rationals(), &shifted.norm)?;
    if norms.len() == 1 {
        return Ok(vec![polynomial::monic(field, g)?]);
    }
    let mut factors = Vec::with_capacity(norms.len());
    for norm in &norms {
        let common = polynomial::gcd(field, &shifted.polynomial, &field.embed_polynomial(norm))?;
        factors.push(shift(field, &common, -shifted.shift)?);
    }
    Ok(factors)
}

/// The first shift `c = 0, 1, …` with a square-free norm, for a square-free
/// `g` of positive degree.
pub(super) fn with_square_free_norm(field: &NumberField<'_>, g: &Over) -> Result<Shifted> {
    let k = field.rationals();
    let mut c = 0;
    loop {
        k.run().check()?;
        let moved = shift(field, g, c)?;
        let found = norm(field, &moved)?;
        let common = polynomial::gcd(k, &found, &polynomial::derivative(k, &found)?)?;
        if common.is_constant() {
            return Ok(Shifted {
                shift: c,
                polynomial: moved,
                norm: found,
            });
        }
        c += 1;
    }
}

/// `g(z − c s)`, `s` the generator of the field.
fn shift(field: &NumberField<'_>, g: &Over, c: i64) -> Result<Over> {
    if c == 0 {
        return Ok(g.clone());
    }
    let step = field.multiply(&field.integer(-c)?, &field.generator()?)?;
    polynomial::compose(field, g, &Polynomial::new(field, vec![step, field.one()]))
}

/// The norm over ℚ of a polynomial over the field, by interpolation: the
/// norm of an element `a(s)` is `res(q, a)` for the monic modulus `q`.
fn norm(field: &NumberField<'_>, g: &Over) -> Result<Polynomial<Rational>> {
    let k = field.rationals();
    let degree = field.degree() * g.degree_or_zero();
    let mut points = Vec::with_capacity(degree + 1);
    let mut values = Vec::with_capacity(degree + 1);
    for index in 0..=degree {
        let point =
            k.integer(i64::try_from(index).map_err(|_| Error::Internal("a degree overflowed"))?)?;
        let value = polynomial::evaluate(field, g, &field.embed(&point))?;
        values.push(polynomial::resultant(k, field.modulus(), &value)?);
        points.push(point);
    }
    polynomial::interpolate(k, &points, &values)
}
