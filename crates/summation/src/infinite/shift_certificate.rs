//! A certificate for the summation theorems that does not trust them: both
//! sides satisfy the same recurrence in a parameter.
//!
//! Let `t_n` be the terms of the series with the sum `S` and the claimed
//! value `V`, and let a dash mean one step of a parameter. Then
//! `t'_n - λ t_n = R(n+1) t_{n+1} - R(n) t_n` with a rational `R`, `R(0) =
//! 0`, and `λ = V'/V`. Where `R(n) t_n` tends to zero, `S' = λ S`, so `S/V`
//! does not change in steps of the parameter, and is its limit:
//!
//! | theorem | step | limit of the series |
//! |---|---|---|
//! | Gauss | `c + 1` | 1 |
//! | Bailey | `c + 2` | 1 |
//! | Whipple | `c + 1` | Bailey's |
//! | Watson | `c + 1` | Gauss's second |
//! | Dixon | `c - 1` | Kummer's |
//! | Kummer, Gauss's second, Dougall | `b - 1`, `a + 2`, `d - 1` | not reduced here |
//!
//! The identity is for all values of the parameters at once. The limits are
//! not part of the certificate.
//!
//! H. S. Wilf, D. Zeilberger, Rational functions certify combinatorial
//! identities, J. Amer. Math. Soc. 3 (1990), 147-158.

use verin_kernel::Error;

use super::growth::leading;
use super::hypergeometric::{Value, ratio_of};
use super::theorems::{Theorem, statement};
use crate::field::{ConstantField, Field, Fraction, FunctionField, integer_roots};
use crate::polynomial::{self, Polynomial};
use crate::recurrence::rational_solutions::rational_solutions;
use crate::shift::shift_fraction;

/// The largest difference of two parameters that is written out.
const STEPS: i64 = 64;

#[derive(Clone, Debug, PartialEq)]
pub struct ShiftRelation<E> {
    /// The step of each parameter of the theorem.
    pub step: Vec<i64>,
    /// `λ = V'/V`.
    pub factor: E,
    /// `R`.
    pub multiplier: Fraction<E>,
    /// `R(n) t_n` is at most a constant times `n` to this power, for a
    /// series at the border of its disk; `None` inside the disk, where it
    /// tends to zero anyway.
    pub power: Option<E>,
}

/// The step in which the quotient of the values is rational.
fn step_of(theorem: Theorem) -> Option<Vec<i64>> {
    Some(match theorem {
        Theorem::Gauss | Theorem::Watson => vec![0, 0, 1],
        Theorem::Kummer => vec![0, -1],
        Theorem::GaussSecond => vec![2, 0],
        Theorem::Bailey => vec![0, 2],
        Theorem::Dixon => vec![0, 0, -1],
        Theorem::Whipple => vec![0, 1, 0],
        Theorem::Dougall => vec![0, 0, 0, -1],
        Theorem::Exponential | Theorem::Binomial | Theorem::Saalschuetz => return None,
    })
}

/// The integer `b - a`, when it is a small one.
fn difference<K: ConstantField>(
    k: &K,
    a: &K::Element,
    b: &K::Element,
) -> Result<Option<i64>, Error> {
    Ok(k.integer_value(&k.subtract(b, a)?)
        .filter(|steps| steps.abs() <= STEPS))
}

/// `Γ(b)/Γ(a)` for `b - a = steps`.
fn gamma_quotient<K: Field>(
    k: &K,
    a: &K::Element,
    b: &K::Element,
    steps: i64,
) -> Result<K::Element, Error> {
    let low = if steps >= 0 { a } else { b };
    let mut product = k.one();
    for i in 0..steps.abs() {
        product = k.multiply(&product, &k.add(low, &k.integer(i)?)?)?;
    }
    if steps >= 0 {
        Ok(product)
    } else {
        k.inverse(&product)
    }
}

/// `V'/V`, for two values of one theorem.
fn value_quotient<K: ConstantField>(
    k: &K,
    value: &Value<K::Element>,
    next: &Value<K::Element>,
) -> Result<Option<K::Element>, Error> {
    let mut quotient = k.one();
    for ((base, old), (_, new)) in value.powers.iter().zip(&next.powers) {
        let Some(steps) = difference(k, old, new)? else {
            return Ok(None);
        };
        let base = if steps < 0 {
            k.inverse(base)?
        } else {
            base.clone()
        };
        for _ in 0..steps.abs() {
            quotient = k.multiply(&quotient, &base)?;
        }
    }
    for ((old, above), (new, _)) in value.gammas.iter().zip(&next.gammas) {
        let Some(steps) = difference(k, old, new)? else {
            return Ok(None);
        };
        let factor = gamma_quotient(k, old, new, steps)?;
        quotient = if *above {
            k.multiply(&quotient, &factor)?
        } else {
            k.divide(&quotient, &factor)?
        };
    }
    Ok(Some(quotient))
}

/// `(b)ₙ/(a)ₙ = Γ(b+n)/Γ(a+n) · Γ(a)/Γ(b)` as a rational function of `n`.
fn term_quotient<K: ConstantField>(
    f: &FunctionField<'_, K>,
    a: &K::Element,
    b: &K::Element,
) -> Result<Option<Fraction<K::Element>>, Error> {
    let k = f.constants;
    let Some(steps) = difference(k, a, b)? else {
        return Ok(None);
    };
    let low = if steps >= 0 { a } else { b };
    let mut product = Polynomial::constant(k, k.one());
    for i in 0..steps.abs() {
        let factor = Polynomial::new(k, vec![k.add(low, &k.integer(i)?)?, k.one()]);
        product = polynomial::multiply(k, &product, &factor)?;
    }
    let product = f.polynomial(&product);
    let product = if steps >= 0 {
        product
    } else {
        f.inverse(&product)?
    };
    let start = gamma_quotient(k, a, b, steps)?;
    Ok(Some(f.scale(&product, &k.inverse(&start)?)?))
}

/// The certificate for a theorem at these parameters, or `None` where a
/// step is not given or no `R` is found. Parameters for which a factor
/// that is divided by vanishes are an error of the caller: with symbols,
/// these factors are recorded.
pub fn shift_relation<K: ConstantField>(
    f: &FunctionField<'_, K>,
    theorem: Theorem,
    parameters: &[K::Element],
) -> Result<Option<ShiftRelation<K::Element>>, Error> {
    match step_of(theorem) {
        Some(step) => shift_relation_by(f, theorem, parameters, step),
        None => Ok(None),
    }
}

/// The certificate for another step: one integer for each parameter.
pub fn shift_relation_by<K: ConstantField>(
    f: &FunctionField<'_, K>,
    theorem: Theorem,
    parameters: &[K::Element],
    step: Vec<i64>,
) -> Result<Option<ShiftRelation<K::Element>>, Error> {
    let k = f.constants;
    if step.len() != parameters.len() {
        return Err(crate::internal("a step is needed for each parameter"));
    }
    let mut next = Vec::with_capacity(parameters.len());
    for (parameter, step) in parameters.iter().zip(&step) {
        next.push(k.add(parameter, &k.integer(*step)?)?);
    }
    let old = statement(k, theorem, parameters)?;
    let new = statement(k, theorem, &next)?;
    let Some(factor) = value_quotient(k, &old.value, &new.value)? else {
        return Ok(None);
    };
    let Some(terms) = terms_quotient(f, &old.series, &new.series)? else {
        return Ok(None);
    };
    let ratio = ratio_of(f, &old.series)?;
    // ρ(n) R(n+1) - R(n) = t'ₙ/tₙ - λ, times the denominator of ρ.
    let right = f.subtract(&terms, &f.constant(&factor))?;
    let operator = [
        polynomial::negate(k, &ratio.denominator)?,
        ratio.numerator.clone(),
    ];
    let right = f.multiply(&right, &f.polynomial(&ratio.denominator))?;
    let solutions = rational_solutions(f, &operator, &[right])?;
    let Some((multiplier, c)) = solutions.basis.iter().find(|(_, c)| !k.is_zero(&c[0])) else {
        return Ok(None);
    };
    let multiplier = f.scale(multiplier, &k.inverse(&c[0])?)?;
    let relation = ShiftRelation {
        step,
        factor,
        power: boundary_power(f, &ratio, &multiplier)?,
        multiplier,
    };
    Ok(verify_shift(f, theorem, parameters, &relation)?.then_some(relation))
}

/// The exponent of `n` in `R(n) tₙ`, for terms with this quotient at the
/// border of the disk of convergence.
fn boundary_power<K: ConstantField>(
    f: &FunctionField<'_, K>,
    ratio: &Fraction<K::Element>,
    multiplier: &Fraction<K::Element>,
) -> Result<Option<K::Element>, Error> {
    let k = f.constants;
    let growth = leading(f, ratio)?;
    let at_border = growth.degree == 0
        && k.rational_value(&growth.scale)
            .is_none_or(|scale| scale.abs() == verin_kernel::Rational::ONE);
    if !at_border {
        return Ok(None);
    }
    let degree = multiplier.numerator.degree_or_zero() as i64
        - multiplier.denominator.degree_or_zero() as i64;
    Ok(Some(k.add(&growth.next, &k.integer(degree)?)?))
}

/// `t'ₙ/tₙ` for two series of one theorem with the same argument.
fn terms_quotient<K: ConstantField>(
    f: &FunctionField<'_, K>,
    old: &super::hypergeometric::Series<K::Element>,
    new: &super::hypergeometric::Series<K::Element>,
) -> Result<Option<Fraction<K::Element>>, Error> {
    if old.argument != new.argument {
        return Ok(None);
    }
    let mut quotient = f.one();
    for (a, b) in old.upper.iter().zip(&new.upper) {
        let Some(part) = term_quotient(f, a, b)? else {
            return Ok(None);
        };
        quotient = f.multiply(&quotient, &part)?;
    }
    for (a, b) in old.lower.iter().zip(&new.lower) {
        let Some(part) = term_quotient(f, a, b)? else {
            return Ok(None);
        };
        quotient = f.divide(&quotient, &part)?;
    }
    Ok(Some(quotient))
}

/// Whether `λ` is the quotient of the values, `R(0) = 0`, `R` has no pole at
/// `0, 1, 2, …`, where the identity is added up, its growth is the one
/// given, and the identity holds, by expanding it.
pub fn verify_shift<K: ConstantField>(
    f: &FunctionField<'_, K>,
    theorem: Theorem,
    parameters: &[K::Element],
    relation: &ShiftRelation<K::Element>,
) -> Result<bool, Error> {
    let k = f.constants;
    if parameters.len() != relation.step.len() {
        return Ok(false);
    }
    let mut next = Vec::with_capacity(parameters.len());
    for (parameter, step) in parameters.iter().zip(&relation.step) {
        next.push(k.add(parameter, &k.integer(*step)?)?);
    }
    let old = statement(k, theorem, parameters)?;
    let new = statement(k, theorem, &next)?;
    let Some(terms) = terms_quotient(f, &old.series, &new.series)? else {
        return Ok(false);
    };
    let ratio = ratio_of(f, &old.series)?;
    let difference = f.subtract(
        &f.multiply(&ratio, &shift_fraction(f, &relation.multiplier, 1)?)?,
        &relation.multiplier,
    )?;
    Ok(
        value_quotient(k, &old.value, &new.value)?.as_ref() == Some(&relation.factor)
            && k.is_zero(&relation.multiplier.numerator.coefficient(k, 0))
            && integer_roots(k, &relation.multiplier.denominator)?
                .last()
                .is_none_or(|root| *root < 0)
            && boundary_power(f, &ratio, &relation.multiplier)? == relation.power
            && difference == f.subtract(&terms, &f.constant(&relation.factor))?,
    )
}
