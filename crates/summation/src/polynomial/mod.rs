//! Dense univariate polynomials over a [`Field`]: coefficients from the
//! constant term up, never with a zero leading coefficient.

mod euclid;

use verin_kernel::Error;

use crate::field::Field;

pub use euclid::{
    divide_with_remainder, extended_gcd, gcd, half_extended_gcd, resultant, square_free,
};

/// Two polynomials: a quotient and remainder, a fraction, ...
pub type Pair<E> = (Polynomial<E>, Polynomial<E>);

/// Bézout coefficients `(s, t)` and the gcd `g`, `s a + t b = g`.
pub type Bezout<E> = (Pair<E>, Polynomial<E>);

#[derive(Clone, Debug, PartialEq)]
pub struct Polynomial<E> {
    coefficients: Vec<E>,
}

impl<E: Clone + PartialEq + std::fmt::Debug> Polynomial<E> {
    pub fn zero() -> Self {
        Polynomial {
            coefficients: Vec::new(),
        }
    }

    /// From coefficients, constant term first; trailing zeros are dropped.
    pub fn new<K: Field<Element = E>>(k: &K, mut coefficients: Vec<E>) -> Self {
        while coefficients.last().is_some_and(|c| k.is_zero(c)) {
            coefficients.pop();
        }
        Polynomial { coefficients }
    }

    pub fn constant<K: Field<Element = E>>(k: &K, value: E) -> Self {
        Self::new(k, vec![value])
    }

    /// `c xⁿ`.
    pub fn monomial<K: Field<Element = E>>(k: &K, value: E, power: usize) -> Self {
        let mut coefficients = vec![k.zero(); power];
        coefficients.push(value);
        Self::new(k, coefficients)
    }

    pub fn coefficients(&self) -> &[E] {
        &self.coefficients
    }

    pub fn is_zero(&self) -> bool {
        self.coefficients.is_empty()
    }

    /// `None` for zero.
    pub fn degree(&self) -> Option<usize> {
        self.coefficients.len().checked_sub(1)
    }

    /// The degree, with zero counted as degree 0.
    pub fn degree_or_zero(&self) -> usize {
        self.degree().unwrap_or(0)
    }

    pub fn leading_coefficient<K: Field<Element = E>>(&self, k: &K) -> E {
        self.coefficients
            .last()
            .cloned()
            .unwrap_or_else(|| k.zero())
    }

    pub fn coefficient<K: Field<Element = E>>(&self, k: &K, power: usize) -> E {
        self.coefficients
            .get(power)
            .cloned()
            .unwrap_or_else(|| k.zero())
    }
}

pub fn add<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    b: &Polynomial<K::Element>,
) -> Result<Polynomial<K::Element>, Error> {
    let length = a.coefficients.len().max(b.coefficients.len());
    let mut result = Vec::with_capacity(length);
    for power in 0..length {
        result.push(
            match (a.coefficients.get(power), b.coefficients.get(power)) {
                (Some(x), Some(y)) => k.add(x, y)?,
                (Some(x), None) | (None, Some(x)) => x.clone(),
                (None, None) => k.zero(),
            },
        );
    }
    Ok(Polynomial::new(k, result))
}

pub fn subtract<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    b: &Polynomial<K::Element>,
) -> Result<Polynomial<K::Element>, Error> {
    add(k, a, &negate(k, b)?)
}

pub fn negate<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
) -> Result<Polynomial<K::Element>, Error> {
    let mut result = Vec::with_capacity(a.coefficients.len());
    for c in &a.coefficients {
        result.push(k.negate(c)?);
    }
    Ok(Polynomial::new(k, result))
}

pub fn scale<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    factor: &K::Element,
) -> Result<Polynomial<K::Element>, Error> {
    if k.is_zero(factor) {
        return Ok(Polynomial::zero());
    }
    if k.is_one(factor) {
        return Ok(a.clone());
    }
    let mut result = Vec::with_capacity(a.coefficients.len());
    for c in &a.coefficients {
        result.push(k.multiply(c, factor)?);
    }
    Ok(Polynomial::new(k, result))
}

pub fn multiply<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    b: &Polynomial<K::Element>,
) -> Result<Polynomial<K::Element>, Error> {
    if a.is_zero() || b.is_zero() {
        return Ok(Polynomial::zero());
    }
    let mut result = vec![k.zero(); a.coefficients.len() + b.coefficients.len() - 1];
    for (i, x) in a.coefficients.iter().enumerate() {
        if k.is_zero(x) {
            continue;
        }
        k.check()?;
        for (j, y) in b.coefficients.iter().enumerate() {
            if k.is_zero(y) {
                continue;
            }
            let product = k.multiply(x, y)?;
            let slot = &mut result[i + j];
            *slot = if k.is_zero(slot) {
                product
            } else {
                k.add(slot, &product)?
            };
        }
    }
    Ok(Polynomial::new(k, result))
}

pub fn power<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    exponent: u32,
) -> Result<Polynomial<K::Element>, Error> {
    if exponent == 0 {
        return Ok(Polynomial::constant(k, k.one()));
    }
    if let Some((leading, below)) = a.coefficients.split_last()
        && below.iter().all(|c| k.is_zero(c))
    {
        // (c t^d)^n = c^n t^(dn). No intermediate zero coefficient
        // vectors are needed, and a unit leading coefficient stays one.
        k.check()?;
        let degree = below
            .len()
            .checked_mul(exponent as usize)
            .ok_or_else(|| crate::internal("polynomial degree overflow"))?;
        let mut coefficient = k.one();
        if !k.is_one(leading) {
            let mut base = leading.clone();
            let mut remaining = exponent;
            while remaining > 0 {
                if remaining % 2 == 1 {
                    coefficient = k.multiply(&coefficient, &base)?;
                }
                remaining /= 2;
                if remaining > 0 {
                    base = k.multiply(&base, &base)?;
                }
            }
        }
        return Ok(Polynomial::monomial(k, coefficient, degree));
    }
    let mut result = Polynomial::constant(k, k.one());
    let mut square = a.clone();
    let mut remaining = exponent;
    while remaining > 0 {
        if remaining % 2 == 1 {
            result = multiply(k, &result, &square)?;
        }
        remaining /= 2;
        if remaining > 0 {
            square = multiply(k, &square, &square)?;
        }
    }
    Ok(result)
}

pub fn derivative<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
) -> Result<Polynomial<K::Element>, Error> {
    let mut result = Vec::with_capacity(a.coefficients.len());
    for (power, c) in a.coefficients.iter().enumerate().skip(1) {
        result.push(k.multiply(c, &k.integer(power as i64)?)?);
    }
    Ok(Polynomial::new(k, result))
}

/// The polynomial integrated term by term, with constant term zero.
pub fn antiderivative<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
) -> Result<Polynomial<K::Element>, Error> {
    let mut result = Vec::with_capacity(a.coefficients.len() + 1);
    result.push(k.zero());
    for (power, c) in a.coefficients.iter().enumerate() {
        result.push(k.divide(c, &k.integer(power as i64 + 1)?)?);
    }
    Ok(Polynomial::new(k, result))
}

/// `a` divided by its leading coefficient (zero stays zero).
pub fn monic<K: Field>(k: &K, a: &Polynomial<K::Element>) -> Result<Polynomial<K::Element>, Error> {
    if a.is_zero() {
        return Ok(a.clone());
    }
    let lead = a.leading_coefficient(k);
    if k.is_one(&lead) {
        return Ok(a.clone());
    }
    scale(k, a, &k.inverse(&lead)?)
}

/// Each coefficient mapped into another field.
pub fn map<K: Field, L: Field>(
    k: &K,
    l: &L,
    a: &Polynomial<K::Element>,
    mut each: impl FnMut(&K::Element) -> Result<L::Element, Error>,
) -> Result<Polynomial<L::Element>, Error> {
    let _ = k;
    let mut result = Vec::with_capacity(a.coefficients.len());
    for c in &a.coefficients {
        result.push(each(c)?);
    }
    Ok(Polynomial::new(l, result))
}

/// The value of `a` at `at`.
pub fn evaluate<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    at: &K::Element,
) -> Result<K::Element, Error> {
    let mut value = k.zero();
    for c in a.coefficients.iter().rev() {
        value = k.add(&k.multiply(&value, at)?, c)?;
    }
    Ok(value)
}

/// `a(x + by)`, by repeated synthetic division.
pub fn translate<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    by: &K::Element,
) -> Result<Polynomial<K::Element>, Error> {
    let mut c = a.coefficients.clone();
    if k.is_zero(by) {
        return Ok(a.clone());
    }
    for start in 0..c.len().saturating_sub(1) {
        k.check()?;
        for index in (start..c.len() - 1).rev() {
            c[index] = k.add(&c[index], &k.multiply(&c[index + 1], by)?)?;
        }
    }
    Ok(Polynomial::new(k, c))
}

/// The monic least common multiple of nonzero `a` and `b`.
pub fn least_common_multiple<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    b: &Polynomial<K::Element>,
) -> Result<Polynomial<K::Element>, Error> {
    let common = gcd(k, a, b)?;
    let (rest, _) = divide_with_remainder(k, a, &common)?;
    monic(k, &multiply(k, &rest, b)?)
}

/// The multiplicity of the factor `p`, of positive degree, in a nonzero
/// `a`, and the cofactor.
pub fn valuation<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    p: &Polynomial<K::Element>,
) -> Result<(usize, Polynomial<K::Element>), Error> {
    if a.is_zero() || p.degree_or_zero() == 0 {
        return Err(crate::internal(
            "a valuation needs a nonzero polynomial and a prime",
        ));
    }
    let mut cofactor = a.clone();
    let mut order = 0;
    loop {
        let (quotient, remainder) = divide_with_remainder(k, &cofactor, p)?;
        if !remainder.is_zero() {
            return Ok((order, cofactor));
        }
        cofactor = quotient;
        order += 1;
    }
}
