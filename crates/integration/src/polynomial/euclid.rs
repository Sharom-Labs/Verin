//! Division, greatest common divisors, resultants, and square-free
//! decomposition over a field.

use verin_kernel::Error;

use super::{Bezout, Pair, Polynomial, derivative, monic, multiply, scale, subtract};
use crate::field::Field;

/// `(q, r)` with `a = q b + r` and `deg r < deg b`; `b` nonzero.
pub(crate) fn divide_with_remainder<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    b: &Polynomial<K::Element>,
) -> Result<Pair<K::Element>, Error> {
    let Some(divisor_degree) = b.degree() else {
        return Err(Error::new(
            verin_kernel::ErrorKind::Internal,
            "polynomial division by zero",
        ));
    };
    let leading = &b.coefficients[divisor_degree];
    if divisor_degree == 0 && k.is_one(leading) {
        k.check()?;
        return Ok((a.clone(), Polynomial::zero()));
    }
    let inverse_lead = k.inverse(leading)?;
    let mut remainder: Vec<K::Element> = a.coefficients.clone();
    let quotient_length = remainder.len().saturating_sub(divisor_degree);
    let mut quotient = vec![k.zero(); quotient_length];
    for shift in (0..quotient_length).rev() {
        k.check()?;
        let lead = &remainder[shift + divisor_degree];
        if k.is_zero(lead) {
            continue;
        }
        let factor = k.multiply(lead, &inverse_lead)?;
        for (index, c) in b.coefficients.iter().enumerate() {
            remainder[shift + index] =
                k.subtract(&remainder[shift + index], &k.multiply(&factor, c)?)?;
        }
        quotient[shift] = factor;
    }
    remainder.truncate(divisor_degree);
    Ok((Polynomial::new(k, quotient), Polynomial::new(k, remainder)))
}

/// The monic greatest common divisor (zero when both are zero).
pub(crate) fn gcd<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    b: &Polynomial<K::Element>,
) -> Result<Polynomial<K::Element>, Error> {
    if let Some(found) = k.faster_gcd(a, b)? {
        return Ok(found);
    }
    euclidean_gcd(k, a, b)
}

/// [`gcd`] by Euclid's algorithm alone.
pub(crate) fn euclidean_gcd<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    b: &Polynomial<K::Element>,
) -> Result<Polynomial<K::Element>, Error> {
    let (mut x, mut y) = (a.clone(), b.clone());
    while !y.is_zero() {
        let (_, r) = divide_with_remainder(k, &x, &y)?;
        x = y;
        y = r;
    }
    monic(k, &x)
}

/// `(s, g)` with `s a ≡ g (mod b)`, `g` the monic gcd and `deg s < deg b`.
pub(crate) fn half_extended_gcd<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    b: &Polynomial<K::Element>,
) -> Result<Pair<K::Element>, Error> {
    let (mut r0, mut r1) = (a.clone(), b.clone());
    let (mut s0, mut s1) = (Polynomial::constant(k, k.one()), Polynomial::zero());
    while !r1.is_zero() {
        let (q, r) = divide_with_remainder(k, &r0, &r1)?;
        let s = subtract(k, &s0, &multiply(k, &q, &s1)?)?;
        r0 = r1;
        r1 = r;
        s0 = s1;
        s1 = s;
    }
    if r0.is_zero() {
        return Ok((s0, r0));
    }
    let inverse = k.inverse(&r0.leading_coefficient(k))?;
    let s = scale(k, &s0, &inverse)?;
    let s = if b.is_zero() {
        s
    } else {
        divide_with_remainder(k, &s, b)?.1
    };
    Ok((s, scale(k, &r0, &inverse)?))
}

/// `(s, t, g)` with `s a + t b = g`, the monic gcd.
pub(crate) fn extended_gcd<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    b: &Polynomial<K::Element>,
) -> Result<Bezout<K::Element>, Error> {
    let (s, g) = half_extended_gcd(k, a, b)?;
    // t = (g - s a) / b, exact.
    let t = if b.is_zero() {
        Polynomial::zero()
    } else {
        divide_with_remainder(k, &subtract(k, &g, &multiply(k, &s, a)?)?, b)?.0
    };
    Ok(((s, t), g))
}

/// The resultant of `a` and `b` (both nonzero) by the Euclidean
/// algorithm over the field.
pub(crate) fn resultant<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    b: &Polynomial<K::Element>,
) -> Result<K::Element, Error> {
    let (mut a, mut b) = (a.clone(), b.clone());
    let mut result = k.one();
    loop {
        let (Some(m), Some(n)) = (a.degree(), b.degree()) else {
            return Ok(k.zero());
        };
        if n == 0 {
            // res(a, c) = c^m.
            let c = b.leading_coefficient(k);
            for _ in 0..m {
                result = k.multiply(&result, &c)?;
            }
            return Ok(result);
        }
        if m == 0 {
            let c = a.leading_coefficient(k);
            for _ in 0..n {
                result = k.multiply(&result, &c)?;
            }
            return Ok(result);
        }
        // res(a, b) = (-1)^(mn) lc(b)^(m - deg r) res(b, r), r = a mod b.
        let (_, r) = divide_with_remainder(k, &a, &b)?;
        if r.is_zero() {
            return Ok(k.zero());
        }
        let lead = b.leading_coefficient(k);
        for _ in 0..(m - r.degree_or_zero()) {
            result = k.multiply(&result, &lead)?;
        }
        if (m * n) % 2 == 1 {
            result = k.negate(&result)?;
        }
        a = b;
        b = r;
    }
}

/// Yun's square-free decomposition of a nonzero `a`: monic `[a₁, a₂, …]`
/// with `a = lc(a) Π aᵢ^i`, each `aᵢ` square-free and pairwise coprime.
pub(crate) fn square_free<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
) -> Result<Vec<Polynomial<K::Element>>, Error> {
    let a = monic(k, a)?;
    if a.degree_or_zero() == 0 {
        return Ok(Vec::new());
    }
    let derivative_a = derivative(k, &a)?;
    let c = gcd(k, &a, &derivative_a)?;
    let mut w = divide_with_remainder(k, &a, &c)?.0;
    let mut y = divide_with_remainder(k, &derivative_a, &c)?.0;
    let mut factors = Vec::new();
    loop {
        let z = subtract(k, &y, &derivative(k, &w)?)?;
        if w.degree_or_zero() == 0 {
            break;
        }
        let g = gcd(k, &w, &z)?;
        factors.push(g.clone());
        w = divide_with_remainder(k, &w, &g)?.0;
        y = divide_with_remainder(k, &z, &g)?.0;
    }
    while factors.last().is_some_and(|f| f.degree_or_zero() == 0) {
        factors.pop();
    }
    Ok(factors)
}
