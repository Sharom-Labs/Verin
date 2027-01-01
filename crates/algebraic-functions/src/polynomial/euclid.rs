//! Division, greatest common divisors, resultants, and square-free
//! decomposition over a field.

use super::{Polynomial, derivative, monic, multiply, scale, subtract};
use crate::error::{Error, Result};
use crate::field::Field;

/// A quotient and a remainder.
type Division<E> = (Polynomial<E>, Polynomial<E>);

/// `(q, r)` with `a = q b + r` and `deg r < deg b`; `b` nonzero.
pub fn divide_with_remainder<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    b: &Polynomial<K::Element>,
) -> Result<Division<K::Element>> {
    let Some(divisor_degree) = b.degree() else {
        return Err(Error::NotInvertible);
    };
    let inverse_lead = k.inverse(&b.coefficients[divisor_degree])?;
    let mut rest = a.coefficients.clone();
    let quotient_length = rest.len().saturating_sub(divisor_degree);
    let mut quotient = vec![k.zero(); quotient_length];
    for shift in (0..quotient_length).rev() {
        k.run().check()?;
        if k.is_zero(&rest[shift + divisor_degree]) {
            continue;
        }
        let factor = k.multiply(&rest[shift + divisor_degree], &inverse_lead)?;
        for (index, c) in b.coefficients.iter().enumerate() {
            rest[shift + index] = k.subtract(&rest[shift + index], &k.multiply(&factor, c)?)?;
        }
        quotient[shift] = factor;
    }
    rest.truncate(divisor_degree);
    Ok((Polynomial::new(k, quotient), Polynomial::new(k, rest)))
}

pub fn remainder<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    b: &Polynomial<K::Element>,
) -> Result<Polynomial<K::Element>> {
    Ok(divide_with_remainder(k, a, b)?.1)
}

/// `a / b` where the theory guarantees that `b` divides `a`.
pub fn divide_exact<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    b: &Polynomial<K::Element>,
) -> Result<Polynomial<K::Element>> {
    let (quotient, rest) = divide_with_remainder(k, a, b)?;
    if !rest.is_zero() {
        return Err(Error::Internal("a polynomial division was not exact"));
    }
    Ok(quotient)
}

/// The monic greatest common divisor (zero when both are zero).
pub fn gcd<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    b: &Polynomial<K::Element>,
) -> Result<Polynomial<K::Element>> {
    if let Some(found) = k.faster_gcd(a, b)? {
        return Ok(found);
    }
    let (mut x, mut y) = (a.clone(), b.clone());
    while !y.is_zero() {
        let rest = remainder(k, &x, &y)?;
        x = y;
        y = rest;
    }
    monic(k, &x)
}

/// `(g, s, t)` with `g = s a + t b` the monic greatest common divisor; `a`
/// and `b` not both zero.
pub fn extended_gcd<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    b: &Polynomial<K::Element>,
) -> Result<(
    Polynomial<K::Element>,
    Polynomial<K::Element>,
    Polynomial<K::Element>,
)> {
    let (mut r0, mut r1) = (a.clone(), b.clone());
    let (mut s0, mut s1) = (Polynomial::one(k), Polynomial::zero());
    let (mut t0, mut t1) = (Polynomial::zero(), Polynomial::one(k));
    while !r1.is_zero() {
        let (q, r) = divide_with_remainder(k, &r0, &r1)?;
        let s = subtract(k, &s0, &multiply(k, &q, &s1)?)?;
        let t = subtract(k, &t0, &multiply(k, &q, &t1)?)?;
        (r0, r1, s0, s1, t0, t1) = (r1, r, s1, s, t1, t);
    }
    let inverse = k.inverse(&r0.leading_coefficient(k))?;
    Ok((
        scale(k, &r0, &inverse)?,
        scale(k, &s0, &inverse)?,
        scale(k, &t0, &inverse)?,
    ))
}

/// Monic, for nonzero `a` and `b`.
pub fn least_common_multiple<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    b: &Polynomial<K::Element>,
) -> Result<Polynomial<K::Element>> {
    let common = gcd(k, a, b)?;
    monic(k, &multiply(k, a, &divide_exact(k, b, &common)?)?)
}

/// The inverse of `a` modulo `m`, of degree below `deg m`;
/// [`Error::NotInvertible`] when they have a common factor.
pub fn inverse_modulo<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    m: &Polynomial<K::Element>,
) -> Result<Polynomial<K::Element>> {
    let (mut r0, mut r1) = (remainder(k, a, m)?, m.clone());
    let (mut s0, mut s1) = (Polynomial::one(k), Polynomial::zero());
    while !r1.is_zero() {
        let (q, r) = divide_with_remainder(k, &r0, &r1)?;
        let s = subtract(k, &s0, &multiply(k, &q, &s1)?)?;
        r0 = r1;
        r1 = r;
        s0 = s1;
        s1 = s;
    }
    if r0.degree() != Some(0) {
        return Err(Error::NotInvertible);
    }
    let inverse = k.inverse(&r0.leading_coefficient(k))?;
    remainder(k, &scale(k, &s0, &inverse)?, m)
}

/// The resultant by Euclid's algorithm.
pub fn resultant<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    b: &Polynomial<K::Element>,
) -> Result<K::Element> {
    let (mut a, mut b) = (a.clone(), b.clone());
    let mut result = k.one();
    loop {
        let (Some(m), Some(n)) = (a.degree(), b.degree()) else {
            return Ok(k.zero());
        };
        // res(a, c) = c^(deg a) for a constant c, and the same for a.
        if n == 0 || m == 0 {
            let (constant, exponent) = if n == 0 { (&b, m) } else { (&a, n) };
            let constant = constant.leading_coefficient(k);
            for _ in 0..exponent {
                result = k.multiply(&result, &constant)?;
            }
            return Ok(result);
        }
        // res(a, b) = (−1)^(m n) lc(b)^(m − deg r) res(b, r), r = a mod b.
        let rest = remainder(k, &a, &b)?;
        let Some(degree) = rest.degree() else {
            return Ok(k.zero());
        };
        let lead = b.leading_coefficient(k);
        for _ in 0..(m - degree) {
            result = k.multiply(&result, &lead)?;
        }
        if (m * n) % 2 == 1 {
            result = k.negate(&result)?;
        }
        a = b;
        b = rest;
    }
}

/// `[a₁, a₂, …]`, monic, with `a = lc(a) Π aᵢ^i`, each `aᵢ` square-free and
/// pairwise coprime. In characteristic `p` only for multiplicities below
/// `p`.
pub fn square_free<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
) -> Result<Vec<Polynomial<K::Element>>> {
    if a.is_constant() {
        return Ok(Vec::new());
    }
    let a = monic(k, a)?;
    let mut common = gcd(k, &a, &derivative(k, &a)?)?;
    let mut rest = divide_exact(k, &a, &common)?;
    let mut factors = Vec::new();
    while !rest.is_constant() {
        let next = gcd(k, &rest, &common)?;
        factors.push(divide_exact(k, &rest, &next)?);
        common = divide_exact(k, &common, &next)?;
        rest = next;
    }
    Ok(factors)
}

/// The monic product of the distinct irreducible factors, in
/// characteristic zero.
pub fn square_free_part<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
) -> Result<Polynomial<K::Element>> {
    let common = gcd(k, a, &derivative(k, a)?)?;
    monic(k, &divide_exact(k, a, &common)?)
}
