//! The shift `n ↦ n + 1` on polynomials and rational functions: integer
//! distances between factors, and quotients of the form `r(n+1)/r(n)`.
//!
//! Y.-K. Man, F. J. Wright, Fast polynomial dispersion computation and its
//! application to indefinite summation, ISSAC 1994, 175-180.

use verin_kernel::Error;

use crate::field::{ConstantField, ExtensionField, Field, Fraction, FunctionField, integer_roots};
use crate::polynomial::{self, Polynomial};

/// `p(n + by)`.
pub fn shift<K: Field>(
    k: &K,
    p: &Polynomial<K::Element>,
    by: i64,
) -> Result<Polynomial<K::Element>, Error> {
    polynomial::translate(k, p, &k.integer(by)?)
}

/// `a(n + by)`. A shift keeps a fraction in lowest terms and its
/// denominator monic.
pub fn shift_fraction<K: Field>(
    f: &FunctionField<'_, K>,
    a: &Fraction<K::Element>,
    by: i64,
) -> Result<Fraction<K::Element>, Error> {
    Ok(Fraction {
        numerator: shift(f.constants, &a.numerator, by)?,
        denominator: shift(f.constants, &a.denominator, by)?,
    })
}

/// The integer `h` with `p(n) = q(n + h)` for monic irreducible `p` and
/// `q`, if there is one.
pub fn distance<K: ConstantField>(
    k: &K,
    p: &Polynomial<K::Element>,
    q: &Polynomial<K::Element>,
) -> Result<Option<i64>, Error> {
    let degree = p.degree_or_zero();
    if degree == 0 || q.degree_or_zero() != degree {
        return Ok(None);
    }
    // The next coefficient of q(n + h) is q's plus degree * h.
    let gap = k.subtract(&p.coefficient(k, degree - 1), &q.coefficient(k, degree - 1))?;
    let gap = k.divide(&gap, &k.integer(degree as i64)?)?;
    let Some(h) = k.integer_value(&gap) else {
        return Ok(None);
    };
    Ok((shift(k, q, h)? == *p).then_some(h))
}

/// The integers `h ≥ 0` for which `a(n)` and `b(n + h)` have a common
/// factor, descending. `a` and `b` are not zero.
pub fn dispersion<K: ConstantField>(
    k: &K,
    a: &Polynomial<K::Element>,
    b: &Polynomial<K::Element>,
) -> Result<Vec<i64>, Error> {
    let mut found = Vec::new();
    let right = k.factor(b)?;
    for (p, _) in k.factor(a)? {
        for (q, _) in &right {
            if let Some(h) = distance(k, &p, q)?
                && h >= 0
                && !found.contains(&h)
            {
                found.push(h);
            }
        }
    }
    found.sort_unstable_by(|x, y| y.cmp(x));
    Ok(found)
}

/// Monic irreducible polynomials, one for each class of factors that differ
/// by an integer shift, and the sum of the exponents of each class in every
/// one of the given fractions.
pub struct Orbits<E> {
    pub representatives: Vec<Polynomial<E>>,
    /// `exponents[i][j]`: orbit `i` in fraction `j`.
    pub exponents: Vec<Vec<i64>>,
}

pub fn orbits<K: ConstantField>(
    k: &K,
    fractions: &[&Fraction<K::Element>],
) -> Result<Orbits<K::Element>, Error> {
    let mut found = Orbits {
        representatives: Vec::new(),
        exponents: Vec::new(),
    };
    for (index, fraction) in fractions.iter().enumerate() {
        for (part, sign) in [(&fraction.numerator, 1), (&fraction.denominator, -1)] {
            if part.is_zero() {
                return Err(crate::internal("zero has no factors"));
            }
            for (factor, multiplicity) in k.factor(part)? {
                let mut place = None;
                for (row, representative) in found.representatives.iter().enumerate() {
                    if distance(k, &factor, representative)?.is_some() {
                        place = Some(row);
                        break;
                    }
                }
                let row = match place {
                    Some(row) => row,
                    None => {
                        found.representatives.push(factor);
                        found.exponents.push(vec![0; fractions.len()]);
                        found.exponents.len() - 1
                    }
                };
                found.exponents[row][index] += sign * multiplicity as i64;
            }
        }
    }
    Ok(found)
}

/// Whether `a = r(n+1)/r(n)` for a rational function `r`, not zero.
///
/// The leading coefficient of such a quotient is one, and along each class
/// of factors that differ by integers its exponents add up to zero;
/// conversely `p(n+h)/p(n)` is the product of `p(n+i+1)/p(n+i)`.
pub fn is_shift_quotient<K: ConstantField>(k: &K, a: &Fraction<K::Element>) -> Result<bool, Error> {
    if a.numerator.is_zero() || !k.is_one(&a.numerator.leading_coefficient(k)) {
        return Ok(false);
    }
    let orbits = orbits(k, &[a])?;
    Ok(orbits.exponents.iter().all(|row| row[0] == 0))
}

/// The integers at which a nonzero `p` over `K(t)` vanishes, ascending: a
/// number of `K` is a root where it is one of the coefficient of every
/// power of `t`.
pub fn integer_roots_in_extension<K: ConstantField>(
    extension: &ExtensionField<'_, K>,
    p: &Polynomial<Polynomial<K::Element>>,
) -> Result<Vec<i64>, Error> {
    let k = extension.base;
    let mut common = Polynomial::zero();
    for power in 0..extension.modulus.degree_or_zero() {
        let part = p
            .coefficients()
            .iter()
            .map(|c| c.coefficient(k, power))
            .collect();
        common = polynomial::gcd(k, &common, &Polynomial::new(k, part))?;
    }
    if common.is_zero() {
        return Err(crate::internal("zero vanishes at every integer"));
    }
    integer_roots(k, &common)
}

/// The longest product written out for a quotient of shifts.
const SPAN: i64 = 300;

/// `r` with `a = r(n+1)/r(n)`, when there is one; `None` also when it would
/// be too large. One factor of `r` for each step between two factors:
/// `p(n+h)/p(n) = s(n+1)/s(n)` for `s = p(n) ⋯ p(n+h-1)`.
pub fn shift_quotient_root<K: ConstantField>(
    f: &FunctionField<'_, K>,
    a: &Fraction<K::Element>,
) -> Result<Option<Fraction<K::Element>>, Error> {
    let k = f.constants;
    if !is_shift_quotient(k, a)? {
        return Ok(None);
    }
    let representatives = orbits(k, &[a])?.representatives;
    let mut root = f.one();
    let mut size = 0;
    for (part, sign) in [(&a.numerator, 1), (&a.denominator, -1)] {
        for (factor, multiplicity) in k.factor(part)? {
            for representative in &representatives {
                let Some(h) = distance(k, &factor, representative)? else {
                    continue;
                };
                size += h.saturating_abs().min(SPAN + 1)
                    * multiplicity as i64
                    * factor.degree_or_zero() as i64;
                if size > SPAN {
                    return Ok(None);
                }
                let mut product = Polynomial::constant(k, k.one());
                for step in h.min(0)..h.max(0) {
                    product = polynomial::multiply(k, &product, &shift(k, representative, step)?)?;
                }
                let power = sign * h.signum() * multiplicity as i64;
                root = f.multiply(&root, &f.power(&f.polynomial(&product), power)?)?;
                break;
            }
        }
    }
    Ok(Some(root))
}
