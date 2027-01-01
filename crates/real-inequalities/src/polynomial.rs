//! Helpers on integer polynomials in the variables `x_0, x_1, ...`, always in
//! lexicographic order. An operation that may change a polynomial by a factor
//! says whether that factor is positive.

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;
use verin_polynomials::{
    IntegerPolynomial, Monomial, MonomialOrder, MultivariateIntegerPolynomial, PolynomialError,
};

use crate::counted;
use crate::limits::{Stop, Work};

/// The polynomials of this crate: integer coefficients, lexicographic order.
pub type Polynomial = MultivariateIntegerPolynomial;

pub(crate) const ORDER: MonomialOrder = MonomialOrder::Lexicographic;

pub(crate) fn zero(count: usize) -> Polynomial {
    Polynomial::zero(count, ORDER)
}

pub(crate) fn constant(count: usize, value: Integer) -> Polynomial {
    Polynomial::constant(count, ORDER, value)
}

pub(crate) fn one(count: usize) -> Polynomial {
    constant(count, Integer::ONE)
}

/// The value of a polynomial without variables (zero included).
pub(crate) fn constant_value(p: &Polynomial) -> Option<Integer> {
    match p.terms() {
        [] => Some(Integer::ZERO),
        [(monomial, coefficient)] if monomial.total_degree() == 0 => Some(coefficient.clone()),
        _ => None,
    }
}

pub(crate) fn degree_in(p: &Polynomial, variable: usize) -> u32 {
    p.terms()
        .iter()
        .map(|(monomial, _)| monomial.exponents()[variable])
        .max()
        .unwrap_or(0)
}

/// The largest variable that occurs.
pub(crate) fn main_variable(p: &Polynomial) -> Option<usize> {
    (0..p.variable_count())
        .rev()
        .find(|&variable| degree_in(p, variable) > 0)
}

pub(crate) fn used_variables(p: &Polynomial) -> Vec<usize> {
    (0..p.variable_count())
        .filter(|&variable| degree_in(p, variable) > 0)
        .collect()
}

/// The coefficients of `1, x, x^2, ...` in `x_variable`; empty for zero.
pub(crate) fn coefficients_in(
    p: &Polynomial,
    variable: usize,
) -> Result<Vec<Polynomial>, PolynomialError> {
    if p.is_zero() {
        return Ok(Vec::new());
    }
    let degree = degree_in(p, variable) as usize;
    let mut terms: Vec<Vec<(Monomial, Integer)>> = vec![Vec::new(); degree + 1];
    for (monomial, coefficient) in p.terms() {
        let power = monomial.exponents()[variable] as usize;
        terms[power].push((monomial.with_exponent(variable, 0), coefficient.clone()));
    }
    terms
        .into_iter()
        .map(|part| Polynomial::new(p.variable_count(), ORDER, part))
        .collect()
}

/// The coefficient of the highest power of `x_variable` (zero for zero).
pub(crate) fn leading_in(p: &Polynomial, variable: usize) -> Result<Polynomial, PolynomialError> {
    let degree = degree_in(p, variable);
    let terms = p
        .terms()
        .iter()
        .filter(|(monomial, _)| monomial.exponents()[variable] == degree)
        .map(|(monomial, coefficient)| (monomial.with_exponent(variable, 0), coefficient.clone()))
        .collect();
    Polynomial::new(p.variable_count(), ORDER, terms)
}

/// `p` without the terms of the highest power of `x_variable`.
pub(crate) fn without_leading(
    p: &Polynomial,
    variable: usize,
) -> Result<Polynomial, PolynomialError> {
    let degree = degree_in(p, variable);
    let terms = p
        .terms()
        .iter()
        .filter(|(monomial, _)| monomial.exponents()[variable] != degree)
        .cloned()
        .collect();
    Polynomial::new(p.variable_count(), ORDER, terms)
}

pub(crate) fn scale(
    p: &Polynomial,
    factor: &Integer,
    run: &Run,
) -> Result<Polynomial, PolynomialError> {
    p.multiply_by_term(&Monomial::one(p.variable_count()), factor, run)
}

/// `p` divided by its content, a positive integer; the sign stays.
pub(crate) fn primitive(p: &Polynomial, run: &Run) -> Result<Polynomial, PolynomialError> {
    if p.is_zero() {
        return Ok(p.clone());
    }
    let content = p.content(run)?;
    if content == Integer::ONE {
        return Ok(p.clone());
    }
    let mut terms = Vec::with_capacity(p.terms().len());
    for (monomial, coefficient) in p.terms() {
        let (quotient, _) = coefficient.divide_floor(&content, run)?;
        terms.push((monomial.clone(), quotient));
    }
    Polynomial::new(p.variable_count(), ORDER, terms)
}

/// `denominator^d * p(x_variable = numerator / denominator)` with `d` the
/// degree of `p` in `x_variable`.
pub(crate) fn substitute_fraction(
    p: &Polynomial,
    variable: usize,
    numerator: &Polynomial,
    denominator: &Polynomial,
    work: &Work<'_>,
) -> Result<Polynomial, Stop> {
    let coefficients = coefficients_in(p, variable)?;
    let Some((last, rest)) = coefficients.split_last() else {
        return Ok(p.clone());
    };
    // Horner's rule, made homogeneous.
    let mut result = last.clone();
    let mut power = one(p.variable_count());
    for coefficient in rest.iter().rev() {
        power = counted::multiply(&power, denominator, work)?;
        result = counted::multiply(&result, numerator, work)?.add(&counted::multiply(
            coefficient,
            &power,
            work,
        )?)?;
    }
    Ok(result)
}

/// A positive multiple of `p(x_variable = value)`.
pub(crate) fn substitute_rational(
    p: &Polynomial,
    variable: usize,
    value: &Rational,
    work: &Work<'_>,
) -> Result<Polynomial, Stop> {
    if degree_in(p, variable) == 0 {
        return Ok(p.clone());
    }
    let count = p.variable_count();
    let numerator = constant(count, value.numerator().clone());
    let denominator = constant(count, value.denominator().clone());
    let result = substitute_fraction(p, variable, &numerator, &denominator, work)?;
    Ok(primitive(&result, work.run())?)
}

/// `p` as a dense polynomial when it uses no variable but `x_variable`.
pub(crate) fn to_univariate(p: &Polynomial, variable: usize) -> Option<IntegerPolynomial> {
    let mut coefficients = vec![Integer::ZERO; degree_in(p, variable) as usize + 1];
    for (monomial, coefficient) in p.terms() {
        let power = monomial.exponents()[variable];
        if monomial.total_degree() != u64::from(power) {
            return None;
        }
        coefficients[power as usize] = coefficient.clone();
    }
    Some(IntegerPolynomial::new(coefficients))
}

pub(crate) fn from_univariate(
    p: &IntegerPolynomial,
    count: usize,
    variable: usize,
) -> Result<Polynomial, PolynomialError> {
    let mut terms = Vec::with_capacity(p.coefficients().len());
    for (power, coefficient) in p.coefficients().iter().enumerate() {
        let power = u32::try_from(power).map_err(|_| PolynomialError::ExponentOverflow)?;
        terms.push((
            Monomial::one(count).with_exponent(variable, power),
            coefficient.clone(),
        ));
    }
    Polynomial::new(count, ORDER, terms)
}

/// `p` with old variable `i` renamed to `names[i]`, in `count` variables.
/// The names are distinct.
pub(crate) fn rename(
    p: &Polynomial,
    names: &[usize],
    count: usize,
) -> Result<Polynomial, PolynomialError> {
    let mut terms = Vec::with_capacity(p.terms().len());
    for (monomial, coefficient) in p.terms() {
        let mut exponents = vec![0u32; count];
        for (old, &exponent) in monomial.exponents().iter().enumerate() {
            if exponent > 0 {
                exponents[names[old]] = exponent;
            }
        }
        terms.push((Monomial::new(exponents), coefficient.clone()));
    }
    Polynomial::new(count, ORDER, terms)
}
