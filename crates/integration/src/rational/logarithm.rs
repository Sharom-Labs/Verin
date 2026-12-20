//! The logarithmic part of `a/d`, `d` square-free and monic, `deg a <
//! deg d`: by the Rothstein–Trager theorem it is `Σ α log(gcd(d, a − α d'))`
//! over the roots `α` of `R(t) = res_x(d, a − t d')`. For each monic
//! irreducible factor `q` of `R`, the gcd is taken once over `K[t]/(q)`,
//! which gives `s(t, x)` for all roots of `q` at once (Trager).
//!
//! `R` is found by evaluation at `t = 0, 1, …, deg d` and interpolation,
//! so only resultants over `K` are needed.

use verin_kernel::Error;

use super::Factoring;
use crate::field::{ExtensionField, Field};
use crate::polynomial::{self, Polynomial};

/// `Σ (α | q(α) = 0) α log(s(α, x))`: `q` monic irreducible over `K`,
/// `s` monic in `x` with coefficients in `K[t]` of degree below `deg q`.
#[derive(Clone, Debug)]
pub(crate) struct LogarithmTerm<E> {
    pub(crate) q: Polynomial<E>,
    pub(crate) s: Polynomial<Polynomial<E>>,
}

pub(crate) fn terms<K: Factoring>(
    k: &K,
    a: &Polynomial<K::Element>,
    d: &Polynomial<K::Element>,
) -> Result<Vec<LogarithmTerm<K::Element>>, Error> {
    if a.is_zero() {
        return Ok(Vec::new());
    }
    let d_derivative = polynomial::derivative(k, d)?;
    if let Some(terms) = k.linear_pole_terms(a, d, &d_derivative)? {
        return Ok(terms);
    }
    let r = k.without_conditions(|| resultant_in_t(k, a, d, &d_derivative))?;
    differential(k, a, d, &d_derivative, k.irreducible_factors(&r)?)
}

/// The tower version uses Dd, including derivatives of the coefficients.
pub(crate) fn differential<K: Factoring>(
    k: &K,
    a: &Polynomial<K::Element>,
    d: &Polynomial<K::Element>,
    d_derivative: &Polynomial<K::Element>,
    factors: Vec<Polynomial<K::Element>>,
) -> Result<Vec<LogarithmTerm<K::Element>>, Error> {
    let mut terms = Vec::new();
    for q in factors {
        k.check()?;
        let extension = ExtensionField::new(k, &q)?;
        let e = &extension;
        let t = e.generator()?;
        let d_extended = polynomial::map(k, e, d, |c| Ok(e.embed(c)))?;
        let a_extended = polynomial::map(k, e, a, |c| Ok(e.embed(c)))?;
        let derivative_extended = polynomial::map(k, e, d_derivative, |c| Ok(e.embed(c)))?;
        let difference = polynomial::subtract(
            e,
            &a_extended,
            &polynomial::scale(e, &derivative_extended, &t)?,
        )?;
        let s = polynomial::gcd(e, &d_extended, &difference)?;
        if s.degree_or_zero() == 0 {
            return Err(crate::internal(
                "a root of the Rothstein–Trager resultant gave no logarithm",
            ));
        }
        terms.push(LogarithmTerm {
            q: extension.modulus.clone(),
            s,
        });
    }
    Ok(terms)
}

/// `res_x(d, a − t d')` as a polynomial in `t`, by interpolation.
pub(crate) fn resultant_in_t<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    d: &Polynomial<K::Element>,
    d_derivative: &Polynomial<K::Element>,
) -> Result<Polynomial<K::Element>, Error> {
    let n = d.degree_or_zero();
    let mut points = Vec::with_capacity(n + 1);
    let mut values = Vec::with_capacity(n + 1);
    for i in 0..=n {
        k.check()?;
        let t = k.integer(i as i64)?;
        let p = polynomial::subtract(k, a, &polynomial::scale(k, d_derivative, &t)?)?;
        let value = if p.is_zero() {
            k.zero()
        } else {
            polynomial::resultant(k, d, &p)?
        };
        points.push(t);
        values.push(value);
    }
    interpolate(k, &points, &values)
}

/// The polynomial of degree below `points.len()` through the points
/// (distinct), by Newton's divided differences.
pub(crate) fn interpolate<K: Field>(
    k: &K,
    points: &[K::Element],
    values: &[K::Element],
) -> Result<Polynomial<K::Element>, Error> {
    let n = points.len();
    let mut differences = values.to_vec();
    for level in 1..n {
        for i in (level..n).rev() {
            let numerator = k.subtract(&differences[i], &differences[i - 1])?;
            let denominator = k.subtract(&points[i], &points[i - level])?;
            differences[i] = k.divide(&numerator, &denominator)?;
        }
    }
    let mut result = Polynomial::constant(k, differences[n - 1].clone());
    for i in (0..n - 1).rev() {
        let factor = Polynomial::new(k, vec![k.negate(&points[i])?, k.one()]);
        result = polynomial::add(
            k,
            &polynomial::multiply(k, &result, &factor)?,
            &Polynomial::constant(k, differences[i].clone()),
        )?;
    }
    Ok(result)
}
