//! Dense polynomials in one variable over a [`Field`]: coefficients from
//! the constant term up, never with a zero leading coefficient.
//!
//! The polynomial crate has one type for each coefficient ring, because its
//! core is extracted to Lean. Here one algorithm must run over the
//! rationals, number fields, and prime fields alike.

mod euclid;

use crate::error::{Error, Result};
use crate::field::Field;

pub use euclid::{
    divide_exact, divide_with_remainder, extended_gcd, gcd, inverse_modulo, least_common_multiple,
    remainder, resultant, square_free, square_free_part,
};

/// Two values of one type.
pub(crate) type Pair<T> = (T, T);

/// Numerators over one common denominator.
pub(crate) type OverDenominator<E> = (Vec<Polynomial<E>>, Polynomial<E>);

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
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

    pub fn one<K: Field<Element = E>>(k: &K) -> Self {
        Self::constant(k, k.one())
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

    /// Zero counts as constant.
    pub fn is_constant(&self) -> bool {
        self.coefficients.len() <= 1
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
) -> Result<Polynomial<K::Element>> {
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
) -> Result<Polynomial<K::Element>> {
    add(k, a, &negate(k, b)?)
}

pub fn negate<K: Field>(k: &K, a: &Polynomial<K::Element>) -> Result<Polynomial<K::Element>> {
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
) -> Result<Polynomial<K::Element>> {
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
) -> Result<Polynomial<K::Element>> {
    if a.is_zero() || b.is_zero() {
        return Ok(Polynomial::zero());
    }
    // The checkpoints are in the outer loop, so it is the shorter one.
    let (short, long) = if a.coefficients.len() <= b.coefficients.len() {
        (a, b)
    } else {
        (b, a)
    };
    let mut result = vec![k.zero(); a.coefficients.len() + b.coefficients.len() - 1];
    for (i, x) in short.coefficients.iter().enumerate() {
        if k.is_zero(x) {
            continue;
        }
        k.run().check()?;
        for (slot, y) in result[i..].iter_mut().zip(&long.coefficients) {
            if !k.is_zero(y) {
                *slot = k.add(slot, &k.multiply(x, y)?)?;
            }
        }
    }
    Ok(Polynomial::new(k, result))
}

pub fn power<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    exponent: usize,
) -> Result<Polynomial<K::Element>> {
    let mut result = Polynomial::one(k);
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

pub fn derivative<K: Field>(k: &K, a: &Polynomial<K::Element>) -> Result<Polynomial<K::Element>> {
    let mut result = Vec::with_capacity(a.coefficients.len());
    for (power, c) in a.coefficients.iter().enumerate().skip(1) {
        let power = i64::try_from(power).map_err(|_| Error::Internal("a degree overflowed"))?;
        result.push(k.multiply(c, &k.integer(power)?)?);
    }
    Ok(Polynomial::new(k, result))
}

/// `a(point)`.
pub fn evaluate<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    point: &K::Element,
) -> Result<K::Element> {
    let mut value = k.zero();
    for c in a.coefficients.iter().rev() {
        value = k.add(&k.multiply(&value, point)?, c)?;
    }
    Ok(value)
}

/// `a(inner(x))`.
pub fn compose<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    inner: &Polynomial<K::Element>,
) -> Result<Polynomial<K::Element>> {
    let mut value = Polynomial::zero();
    for c in a.coefficients.iter().rev() {
        value = add(
            k,
            &multiply(k, &value, inner)?,
            &Polynomial::constant(k, c.clone()),
        )?;
    }
    Ok(value)
}

/// `a` divided by its leading coefficient (zero stays zero).
pub fn monic<K: Field>(k: &K, a: &Polynomial<K::Element>) -> Result<Polynomial<K::Element>> {
    if a.is_zero() {
        return Ok(a.clone());
    }
    scale(k, a, &k.inverse(&a.leading_coefficient(k))?)
}

/// The polynomial of degree below `points.len()` through the points, whose
/// first coordinates are distinct, by Newton's divided differences.
pub fn interpolate<K: Field>(
    k: &K,
    points: &[K::Element],
    values: &[K::Element],
) -> Result<Polynomial<K::Element>> {
    let mut differences = values.to_vec();
    for level in 1..points.len() {
        for i in (level..points.len()).rev() {
            let numerator = k.subtract(&differences[i], &differences[i - 1])?;
            let denominator = k.subtract(&points[i], &points[i - level])?;
            differences[i] = k.divide(&numerator, &denominator)?;
        }
    }
    let mut result = Polynomial::zero();
    for (point, difference) in points.iter().zip(&differences).rev() {
        let factor = Polynomial::new(k, vec![k.negate(point)?, k.one()]);
        result = add(
            k,
            &multiply(k, &result, &factor)?,
            &Polynomial::constant(k, difference.clone()),
        )?;
    }
    Ok(result)
}
