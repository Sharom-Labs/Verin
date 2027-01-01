//! The local solutions of an operator at its singular points, as far as a
//! solution with a rational logarithmic derivative can use them.
//!
//! With a local coordinate `τ` and `δ = τ d/dτ`, a solution behaves as
//! `exp(-Σ cⱼ τ⁻ʲ / j) τᵉ (1 + ...)`, so `δ y / y = Σ cⱼ τ⁻ʲ + e + ...`. The
//! `cⱼ` are found slope by slope from the Newton polygon of the operator
//! written in `δ`, and `e` is a root of the indicial polynomial. Slopes that
//! are not integers belong to ramified solutions, whose logarithmic
//! derivatives are not rational over any field of constants.
//!
//! E. Beke, Die Irreducibilität der homogenen linearen
//! Differentialgleichungen, Math. Ann. 45 (1894), 278-294;
//! M. van Hoeij, Factorization of differential operators with rational
//! functions coefficients, J. Symbolic Computation 24 (1997), 537-561.

use verin_kernel::Error;

use super::{Operator, clear_denominators};
use crate::field::{ConstantField, ExtensionField, Field, Fraction, FunctionField, roots};
use crate::polynomial::{self, Polynomial};

/// `δ y / y = Σ irregular[j - 1] τ⁻ʲ + power + ...`.
#[derive(Clone, Debug, PartialEq)]
pub struct Exponent<E> {
    pub irregular: Vec<E>,
    pub power: E,
}

#[derive(Clone, Debug)]
pub struct LocalExponents<E> {
    pub exponents: Vec<Exponent<E>>,
    /// Some exponent lies in an extension of the field and is left out.
    pub outside_field: bool,
}

/// The conjugate points at the roots of one irreducible factor. Exponents
/// are in `K[t]/(factor)`, as functions of the root `t`.
#[derive(Clone, Debug)]
pub struct FinitePoint<E> {
    pub factor: Polynomial<E>,
    pub local: LocalExponents<Polynomial<E>>,
}

#[derive(Clone, Debug)]
pub struct Singularities<E> {
    pub finite: Vec<FinitePoint<E>>,
    /// In the coordinate `τ = 1/x`.
    pub infinity: LocalExponents<E>,
}

/// The exponents at the zeros of the leading coefficient and at infinity.
pub fn singular_points<K: ConstantField>(
    f: &FunctionField<'_, K>,
    a: &Operator<K::Element>,
) -> Result<Singularities<K::Element>, Error> {
    let k = f.constants;
    let (coefficients, _) = clear_denominators(f, a)?;
    let Some(lead) = coefficients.last() else {
        return Err(crate::internal("the zero operator has no singular points"));
    };
    let mut finite = Vec::new();
    for (factor, _) in k.factor(lead)? {
        let extension = ExtensionField::new(k, &factor)?;
        let at = extension.generator()?;
        let mut shifted = Vec::with_capacity(coefficients.len());
        for c in &coefficients {
            let c = polynomial::map(k, &extension, c, |c| Ok(extension.embed(c)))?;
            shifted.push(polynomial::translate(&extension, &c, &at)?);
        }
        let local = at_zero(&extension, &shifted)?;
        finite.push(FinitePoint { factor, local });
    }
    Ok(Singularities {
        finite,
        infinity: at_infinity(k, &coefficients)?,
    })
}

/// The coefficients of `λ(λ - 1)⋯(λ - n + 1)`.
pub fn falling_factorial<K: Field>(k: &K, n: usize) -> Result<Polynomial<K::Element>, Error> {
    let mut product = Polynomial::constant(k, k.one());
    for shift in 0..n {
        let factor = Polynomial::new(k, vec![k.integer(-(shift as i64))?, k.one()]);
        product = polynomial::multiply(k, &product, &factor)?;
    }
    Ok(product)
}

/// The exponents at `τ = 0` of `Σ aᵢ(τ) (d/dτ)ⁱ`: with
/// `(d/dτ)ⁱ = τ⁻ⁱ δ(δ - 1)⋯(δ - i + 1)`.
pub fn at_zero<K: ConstantField>(
    k: &K,
    coefficients: &[Polynomial<K::Element>],
) -> Result<LocalExponents<K::Element>, Error> {
    let f = FunctionField::new(k);
    let mut operator = vec![f.zero(); coefficients.len()];
    for (order, a) in coefficients.iter().enumerate() {
        let scale = f.fraction(a, &Polynomial::monomial(k, k.one(), order))?;
        for (power, c) in falling_factorial(k, order)?
            .coefficients()
            .iter()
            .enumerate()
        {
            operator[power] = f.add(&operator[power], &f.scale(&scale, c)?)?;
        }
    }
    exponents(&f, operator)
}

/// The exponents at infinity: with `x = 1/τ`,
/// `(d/dx)ⁱ = τⁱ (-δ)(-δ - 1)⋯(-δ - i + 1)`.
pub fn at_infinity<K: ConstantField>(
    k: &K,
    coefficients: &[Polynomial<K::Element>],
) -> Result<LocalExponents<K::Element>, Error> {
    let f = FunctionField::new(k);
    let mut operator = vec![f.zero(); coefficients.len()];
    for (order, a) in coefficients.iter().enumerate() {
        if a.is_zero() {
            continue;
        }
        let mut reversed = a.coefficients().to_vec();
        reversed.reverse();
        let scale = f.fraction(
            &polynomial::multiply(
                k,
                &Polynomial::new(k, reversed),
                &Polynomial::monomial(k, k.one(), order),
            )?,
            &Polynomial::monomial(k, k.one(), a.degree_or_zero()),
        )?;
        for (power, c) in falling_factorial(k, order)?
            .coefficients()
            .iter()
            .enumerate()
        {
            let c = if power % 2 == 1 {
                k.negate(c)?
            } else {
                c.clone()
            };
            operator[power] = f.add(&operator[power], &f.scale(&scale, &c)?)?;
        }
    }
    exponents(&f, operator)
}

/// The order of a nonzero `a` at zero and its leading coefficient there.
fn leading_term<K: Field>(k: &K, a: &Fraction<K::Element>) -> Result<(i64, K::Element), Error> {
    let lowest = |p: &Polynomial<K::Element>| {
        p.coefficients()
            .iter()
            .position(|c| !k.is_zero(c))
            .unwrap_or(0)
    };
    let (above, below) = (lowest(&a.numerator), lowest(&a.denominator));
    let value = k.divide(
        &a.numerator.coefficient(k, above),
        &a.denominator.coefficient(k, below),
    )?;
    Ok((above as i64 - below as i64, value))
}

fn exponents<K: ConstantField>(
    f: &FunctionField<'_, K>,
    operator: Vec<Fraction<K::Element>>,
) -> Result<LocalExponents<K::Element>, Error> {
    let mut found = LocalExponents {
        exponents: Vec::new(),
        outside_field: false,
    };
    collect(f, &operator, i64::MAX, &[], &mut found)?;
    Ok(found)
}

/// Adds the exponents of `Σ bᵢ δⁱ` whose irregular part has order below
/// `bound`, each with `above` (the higher orders, already removed).
fn collect<K: ConstantField>(
    f: &FunctionField<'_, K>,
    operator: &[Fraction<K::Element>],
    bound: i64,
    above: &[(i64, K::Element)],
    found: &mut LocalExponents<K::Element>,
) -> Result<(), Error> {
    let k = f.constants;
    f.check()?;
    let mut terms = Vec::new();
    for (power, b) in operator.iter().enumerate() {
        if !f.is_zero(b) {
            let (order, lead) = leading_term(k, b)?;
            terms.push((power as i64, order, lead));
        }
    }
    let mut steepest: i64 = 0;
    for (i, (low, low_order, _)) in terms.iter().enumerate() {
        for (high, high_order, _) in &terms[i + 1..] {
            steepest = steepest.max((high_order - low_order).div_euclid(high - low));
        }
    }
    for slope in (1..=steepest.min(bound.saturating_sub(1))).rev() {
        let edge = edge(k, &terms, slope);
        let (values, others) = roots(k, &edge)?;
        found.outside_field |= others;
        for value in values.iter().filter(|value| !k.is_zero(value)) {
            let turn = f.fraction(
                &Polynomial::constant(k, value.clone()),
                &Polynomial::monomial(k, k.one(), slope as usize),
            )?;
            let mut above = above.to_vec();
            above.push((slope, value.clone()));
            collect(f, &substitute(f, operator, &turn)?, slope, &above, found)?;
        }
    }
    let indicial = edge(k, &terms, 0);
    let (powers, others) = roots(k, &indicial)?;
    found.outside_field |= others;
    let length = above.iter().map(|(slope, _)| *slope).max().unwrap_or(0) as usize;
    let mut irregular = vec![k.zero(); length];
    for (slope, value) in above {
        irregular[*slope as usize - 1] = value.clone();
    }
    for power in powers {
        found.exponents.push(Exponent {
            irregular: irregular.clone(),
            power,
        });
    }
    Ok(())
}

/// The polynomial in `c` whose nonzero roots make the lowest terms of the
/// operator cancel for `δ y / y ~ c τ^(-slope)`.
fn edge<K: Field>(k: &K, terms: &[(i64, i64, K::Element)], slope: i64) -> Polynomial<K::Element> {
    let height = |(power, order, _): &(i64, i64, K::Element)| order - slope * power;
    let lowest = terms.iter().map(height).min().unwrap_or(0);
    let length = terms.last().map_or(0, |(power, _, _)| *power as usize + 1);
    let mut coefficients = vec![k.zero(); length];
    for term in terms.iter().filter(|term| height(term) == lowest) {
        coefficients[term.0 as usize] = term.2.clone();
    }
    Polynomial::new(k, coefficients)
}

/// `Σ bᵢ (δ + u)ⁱ`.
fn substitute<K: Field>(
    f: &FunctionField<'_, K>,
    operator: &[Fraction<K::Element>],
    u: &Fraction<K::Element>,
) -> Result<Vec<Fraction<K::Element>>, Error> {
    let mut sum = vec![f.zero(); operator.len()];
    let mut raised = vec![f.one()];
    for (power, b) in operator.iter().enumerate() {
        if power > 0 {
            // (δ + u) Σ rⱼ δʲ = Σ (τ rⱼ' + u rⱼ) δʲ + rⱼ δʲ⁺¹
            let mut next = vec![f.zero(); raised.len() + 1];
            for (index, r) in raised.iter().enumerate() {
                let slope = f.multiply(&f.variable(), &f.derivative(r)?)?;
                let low = f.add(&slope, &f.multiply(u, r)?)?;
                next[index] = f.add(&next[index], &low)?;
                next[index + 1] = f.add(&next[index + 1], r)?;
            }
            raised = next;
        }
        for (index, r) in raised.iter().enumerate() {
            sum[index] = f.add(&sum[index], &f.multiply(b, r)?)?;
        }
    }
    Ok(sum)
}
