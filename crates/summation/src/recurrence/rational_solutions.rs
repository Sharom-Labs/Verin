//! The rational solutions of `Σ aᵢ(n) y(n+i) = Σ cⱼ gⱼ(n)` with constants
//! `cⱼ`: a denominator that every solution divides, then the polynomial
//! solutions for the numerator.
//!
//! S. A. Abramov, Rational solutions of linear difference and q-difference
//! equations with polynomial coefficients, ISSAC 1995, 285-289.

use verin_kernel::Error;

use super::clear_denominators;
use super::polynomial_solutions::{DEGREE, polynomial_solutions};
use crate::field::{ConstantField, Field, Fraction, FunctionField};
use crate::polynomial::{self, Polynomial};
use crate::shift::{dispersion, shift};

/// Every pair `(y, c)` with `L y = Σ cⱼ gⱼ` and `y` rational.
#[derive(Clone, Debug)]
pub struct RationalSolutions<E> {
    /// A basis of the pairs, as a vector space over the constants.
    pub basis: Vec<(Fraction<E>, Vec<E>)>,
    /// A solution could have a degree, or a denominator of a degree, above
    /// the limit, and would be missing.
    pub truncated: bool,
}

/// A polynomial that the denominator of every rational solution divides,
/// for an operator with polynomial right sides and with `a₀` and `aᵣ` not
/// zero; `None` above the degree limit.
///
/// The poles of `y` farthest to the right and left along an integer line
/// have to be met by zeros of `aᵣ(n-r)` and `a₀(n)`; the pairs are taken
/// out from the largest distance down (Abramov's algorithm).
pub fn universal_denominator<K: ConstantField>(
    k: &K,
    coefficients: &[Polynomial<K::Element>],
) -> Result<Option<Polynomial<K::Element>>, Error> {
    let (Some(first), Some(last)) = (coefficients.first(), coefficients.last()) else {
        return Err(crate::internal(
            "the zero operator has no denominator bound",
        ));
    };
    let order = coefficients.len() as i64 - 1;
    let mut a = shift(k, last, -order)?;
    let mut b = first.clone();
    let mut denominator = Polynomial::constant(k, k.one());
    for h in dispersion(k, &a, &b)? {
        k.check()?;
        let common = polynomial::gcd(k, &a, &shift(k, &b, h)?)?;
        let degree = common.degree_or_zero() as i64;
        if degree == 0 {
            continue;
        }
        let size = h
            .checked_add(1)
            .and_then(|count| count.checked_mul(degree))
            .and_then(|size| size.checked_add(denominator.degree_or_zero() as i64));
        if size.is_none_or(|size| size > DEGREE) {
            return Ok(None);
        }
        a = polynomial::divide_with_remainder(k, &a, &common)?.0;
        b = polynomial::divide_with_remainder(k, &b, &shift(k, &common, -h)?)?.0;
        for i in 0..=h {
            denominator = polynomial::multiply(k, &denominator, &shift(k, &common, -i)?)?;
        }
    }
    Ok(Some(denominator))
}

/// All solutions for the operator with these coefficients; the first and
/// the last are not zero.
pub fn rational_solutions<K: ConstantField>(
    f: &FunctionField<'_, K>,
    coefficients: &[Polynomial<K::Element>],
    right: &[Fraction<K::Element>],
) -> Result<RationalSolutions<K::Element>, Error> {
    let k = f.constants;
    if coefficients.first().is_none_or(Polynomial::is_zero)
        || coefficients.last().is_none_or(Polynomial::is_zero)
    {
        return Err(crate::internal(
            "the first and last coefficient must not be zero",
        ));
    }
    // With polynomial right sides, the poles that they force on a solution
    // are zeros of the coefficients too.
    let (right, common) = clear_denominators(f, right)?;
    let mut scaled = Vec::with_capacity(coefficients.len());
    for a in coefficients {
        scaled.push(polynomial::multiply(k, a, &common)?);
    }
    let bound = universal_denominator(k, &scaled)?;
    let truncated = bound.is_none();
    let denominator = bound.unwrap_or_else(|| Polynomial::constant(k, k.one()));

    // y = z/U: Σ aᵢ z(n+i)/U(n+i) = g, times the common denominator.
    let mut quotients = Vec::with_capacity(scaled.len());
    for (index, a) in scaled.iter().enumerate() {
        quotients.push(f.fraction(a, &shift(k, &denominator, index as i64)?)?);
    }
    let (inner, multiplier) = clear_denominators(f, &quotients)?;
    let mut inner_right = Vec::with_capacity(right.len());
    for g in &right {
        inner_right.push(polynomial::multiply(k, g, &multiplier)?);
    }
    let found = polynomial_solutions(k, &inner, &inner_right)?;
    let mut basis = Vec::with_capacity(found.basis.len());
    for (numerator, constants) in found.basis {
        basis.push((f.fraction(&numerator, &denominator)?, constants));
    }
    Ok(RationalSolutions {
        basis,
        truncated: truncated || found.truncated,
    })
}
