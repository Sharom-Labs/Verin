//! `Σ_{n≥a} R(n)` for a rational function `R` over the constants.
//!
//! With the partial fractions `R = Σ_s Σ_j c_j(s)/(n - s)^j`, `s` running
//! through the roots of the denominator, and `Σ_s c₁(s) = 0`,
//!
//! `Σ_{n≥a} R(n) = Σ_s Σ_j (-1)^j c_j(s)/(j-1)! · ψ^(j-1)(a - s)`.
//!
//! (NIST Digital Library of Mathematical Functions, 5.7.6, 5.15.1, 5.19.)
//! The sum converges exactly when the degree of `R` is at most -2, and then
//! the residues add up to zero. The roots stay exact: a part stands for all
//! roots of an irreducible factor.

use verin_kernel::Error;

use crate::field::{ConstantField, ExtensionField, Field, Fraction, FunctionField, integer_roots};
use crate::polynomial::{self, Polynomial};
use crate::sequence::lift;
use crate::shift::shift_fraction;

/// The partial fractions at the roots `s` of `modulus`.
#[derive(Clone, Debug, PartialEq)]
pub struct Part<E> {
    pub modulus: Polynomial<E>,
    /// `c₁, c₂, …` as polynomials in the root.
    pub coefficients: Vec<Polynomial<E>>,
}

/// The value `Σ_s Σ_j (-1)^j c_j(s)/(j-1)! ψ^(j-1)(from - s)`.
#[derive(Clone, Debug, PartialEq)]
pub struct PolygammaSum<E> {
    pub from: i64,
    pub parts: Vec<Part<E>>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum RationalSum<E> {
    Value(PolygammaSum<E>),
    /// The partial sums have no finite limit.
    Divergent,
    /// A term is not defined: the denominator vanishes at this index.
    Undefined {
        index: i64,
    },
}

/// The partial fractions of a proper `a`.
pub fn partial_fractions<K: ConstantField>(
    f: &FunctionField<'_, K>,
    a: &Fraction<K::Element>,
) -> Result<Vec<Part<K::Element>>, Error> {
    let k = f.constants;
    let mut parts = Vec::new();
    for (modulus, multiplicity) in k.factor(&a.denominator)? {
        k.check()?;
        let extension = ExtensionField::new(k, &modulus)?;
        let root = extension.generator()?;
        let near = |p: &Polynomial<K::Element>| {
            polynomial::translate(&extension, &lift(k, &extension, p)?, &root)
        };
        // a(s + u) = u^(-m) numerator/rest, as a power series in u.
        let numerator = near(&a.numerator)?;
        let denominator = near(&a.denominator)?;
        let inverse = extension.inverse(&denominator.coefficient(&extension, multiplicity))?;
        let mut series: Vec<Polynomial<K::Element>> = Vec::with_capacity(multiplicity);
        for power in 0..multiplicity {
            let mut value = numerator.coefficient(&extension, power);
            for (earlier, c) in series.iter().enumerate() {
                let d = denominator.coefficient(&extension, multiplicity + power - earlier);
                value = extension.subtract(&value, &extension.multiply(c, &d)?)?;
            }
            series.push(extension.multiply(&value, &inverse)?);
        }
        series.reverse();
        parts.push(Part {
            modulus,
            coefficients: series,
        });
    }
    Ok(parts)
}

/// The sum of partial fractions as one fraction, by a different way:
/// `Σ_s c(s)/(x-s)` is `(c q' mod q)/q`, and `Σ_s c(s)/(x-s)^j` comes from
/// its derivatives.
pub fn recombine<K: ConstantField>(
    f: &FunctionField<'_, K>,
    parts: &[Part<K::Element>],
) -> Result<Fraction<K::Element>, Error> {
    let k = f.constants;
    let mut total = f.zero();
    for part in parts {
        let extension = ExtensionField::new(k, &part.modulus)?;
        for (index, c) in part.coefficients.iter().enumerate() {
            let mut value = extension.sum_over_conjugates(c)?;
            for step in 1..=index {
                value = f.scale(&f.derivative(&value)?, &k.ratio(-1, step as i64)?)?;
            }
            total = f.add(&total, &value)?;
        }
    }
    Ok(total)
}

/// `Σ_{n≥from} a(n)`. Every value of `a` at an integer from `from` on has
/// to be defined; what was canceled before is the caller's concern.
pub fn rational_sum<K: ConstantField>(
    f: &FunctionField<'_, K>,
    a: &Fraction<K::Element>,
    from: i64,
) -> Result<RationalSum<K::Element>, Error> {
    let k = f.constants;
    if let Some(index) = integer_roots(k, &a.denominator)?
        .into_iter()
        .find(|root| *root >= from)
    {
        return Ok(RationalSum::Undefined { index });
    }
    if f.is_zero(a) {
        return Ok(RationalSum::Value(PolygammaSum {
            from,
            parts: Vec::new(),
        }));
    }
    if a.denominator.degree_or_zero() < a.numerator.degree_or_zero() + 2 {
        return Ok(RationalSum::Divergent);
    }
    let parts = partial_fractions(f, a)?;
    if recombine(f, &parts)? != *a {
        return Err(crate::internal("partial fractions fail their check"));
    }
    Ok(RationalSum::Value(PolygammaSum { from, parts }))
}

/// `Σ_{n≥from} (-1)^(n-from) a(n)`, in the order of the index: the sum of
/// `a(from+2m) - a(from+2m+1)` over `m ≥ 0`. Pairing neighbors changes
/// nothing, since the terms tend to zero where the sum converges.
pub fn alternating_rational_sum<K: ConstantField>(
    f: &FunctionField<'_, K>,
    a: &Fraction<K::Element>,
    from: i64,
) -> Result<RationalSum<K::Element>, Error> {
    let k = f.constants;
    if let Some(index) = integer_roots(k, &a.denominator)?
        .into_iter()
        .find(|root| *root >= from)
    {
        return Ok(RationalSum::Undefined { index });
    }
    if !f.is_zero(a) && a.denominator.degree_or_zero() <= a.numerator.degree_or_zero() {
        return Ok(RationalSum::Divergent);
    }
    let even = at_double(f, &shift_fraction(f, a, from)?)?;
    let odd = at_double(f, &shift_fraction(f, a, from + 1)?)?;
    rational_sum(f, &f.subtract(&even, &odd)?, 0)
}

/// `a(2m)` as a fraction in `m`.
fn at_double<K: ConstantField>(
    f: &FunctionField<'_, K>,
    a: &Fraction<K::Element>,
) -> Result<Fraction<K::Element>, Error> {
    let k = f.constants;
    let two = k.integer(2)?;
    let double = |p: &Polynomial<K::Element>| {
        let mut power = k.one();
        let mut coefficients = Vec::with_capacity(p.coefficients().len());
        for c in p.coefficients() {
            coefficients.push(k.multiply(c, &power)?);
            power = k.multiply(&power, &two)?;
        }
        Ok::<_, Error>(Polynomial::new(k, coefficients))
    };
    f.fraction(&double(&a.numerator)?, &double(&a.denominator)?)
}
