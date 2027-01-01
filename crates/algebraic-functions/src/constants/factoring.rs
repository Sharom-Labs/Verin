//! Factoring over an algebraic extension by norms (Trager 1976). The base
//! has characteristic zero, which is all that the argument uses.

use crate::error::{Error, Result};
use crate::field::{AlgebraicExtension, BaseField, Field};
use crate::polynomial::{self, Polynomial};

/// A polynomial over an extension of the field with elements `E`.
pub(super) type Over<E> = Polynomial<Polynomial<E>>;

/// `g(z − c s)` with a square-free norm over the base, and that norm.
pub(super) struct Shifted<E> {
    pub(super) shift: i64,
    pub(super) polynomial: Over<E>,
    pub(super) norm: Polynomial<E>,
}

/// The monic irreducible factors over `field` of a square-free polynomial.
///
/// For `h(z) = g(z − c s)` with a square-free norm `N`, the irreducible
/// factors of `h` are the `gcd(h, Nᵢ)` for the irreducible factors `Nᵢ` of
/// `N` over the base, one for each. Only finitely many `c` give a norm with a
/// repeated factor.
pub fn factor_over<K: BaseField>(
    field: &AlgebraicExtension<K>,
    g: &Over<K::Element>,
) -> Result<Vec<Over<K::Element>>> {
    if g.is_constant() {
        return Ok(Vec::new());
    }
    if g.degree() == Some(1) {
        return Ok(vec![polynomial::monic(field, g)?]);
    }
    let shifted = with_square_free_norm(field, g)?;
    let norms = field.base().factor(&shifted.norm)?;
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
pub(super) fn with_square_free_norm<K: BaseField>(
    field: &AlgebraicExtension<K>,
    g: &Over<K::Element>,
) -> Result<Shifted<K::Element>> {
    let k = field.base();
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
fn shift<K: BaseField>(
    field: &AlgebraicExtension<K>,
    g: &Over<K::Element>,
    c: i64,
) -> Result<Over<K::Element>> {
    if c == 0 {
        return Ok(g.clone());
    }
    let step = field.multiply(&field.integer(-c)?, &field.generator()?)?;
    polynomial::compose(field, g, &Polynomial::new(field, vec![step, field.one()]))
}

/// The norm over the base of a polynomial over the field, by
/// interpolation.
fn norm<K: BaseField>(
    field: &AlgebraicExtension<K>,
    g: &Over<K::Element>,
) -> Result<Polynomial<K::Element>> {
    let k = field.base();
    let degree = field.degree() * g.degree_or_zero();
    let mut points = Vec::with_capacity(degree + 1);
    let mut values = Vec::with_capacity(degree + 1);
    for index in 0..=degree {
        let point =
            k.integer(i64::try_from(index).map_err(|_| Error::Internal("a degree overflowed"))?)?;
        let value = polynomial::evaluate(field, g, &field.embed(&point))?;
        values.push(field.norm(&value)?);
        points.push(point);
    }
    polynomial::interpolate(k, &points, &values)
}
