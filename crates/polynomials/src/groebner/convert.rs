//! Between the public polynomial types and the working representation.

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;
use verin_number_theory::{Modulus, remainder_u64};

use crate::{
    Monomial, MonomialOrder, MultivariateIntegerPolynomial, MultivariateRationalPolynomial,
    PolynomialError,
};

use super::sparse::Sparse;

/// The common number of variables and order of `polynomials`; `None` when
/// there are none.
pub(crate) fn ring_of<'a, I>(
    mut rings: I,
) -> Result<Option<(usize, MonomialOrder)>, PolynomialError>
where
    I: Iterator<Item = (usize, MonomialOrder)> + 'a,
{
    let Some(first) = rings.next() else {
        return Ok(None);
    };
    for ring in rings {
        if ring != first {
            return Err(PolynomialError::DifferentRings);
        }
    }
    Ok(Some(first))
}

fn row(monomial: &Monomial) -> Vec<u32> {
    let exponents = monomial.exponents();
    let mut row = Vec::with_capacity(exponents.len() + 1);
    row.push(0);
    let mut degree: u32 = 0;
    for &exponent in exponents {
        degree = degree.saturating_add(exponent);
        row.push(exponent);
    }
    row[0] = degree;
    row
}

fn exponents(row: &[u32]) -> Monomial {
    Monomial::from_slice(&row[1..])
}

/// Checks that total degrees fit in `u32`.
fn check_degree(row: &[u32]) -> Result<(), PolynomialError> {
    let sum: u64 = row[1..].iter().map(|&e| u64::from(e)).sum();
    if sum > u64::from(u32::MAX) {
        return Err(PolynomialError::ExponentOverflow);
    }
    Ok(())
}

pub(crate) fn from_integer(
    polynomial: &MultivariateIntegerPolynomial,
) -> Result<Sparse<Integer>, PolynomialError> {
    let mut sparse =
        Sparse::with_capacity(polynomial.variable_count() + 1, polynomial.terms().len());
    for (monomial, coefficient) in polynomial.terms() {
        let row = row(monomial);
        check_degree(&row)?;
        sparse.push(&row, coefficient.clone());
    }
    Ok(sparse)
}

pub(crate) fn from_rational(
    polynomial: &MultivariateRationalPolynomial,
) -> Result<Sparse<Rational>, PolynomialError> {
    let mut sparse =
        Sparse::with_capacity(polynomial.variable_count() + 1, polynomial.terms().len());
    for (monomial, coefficient) in polynomial.terms() {
        let row = row(monomial);
        check_degree(&row)?;
        sparse.push(&row, coefficient.clone());
    }
    Ok(sparse)
}

/// The polynomial times the least common multiple of its denominators.
pub(crate) fn cleared(
    polynomial: &Sparse<Rational>,
    run: &Run,
) -> Result<Sparse<Integer>, PolynomialError> {
    let mut multiple = Integer::ONE;
    for coefficient in &polynomial.coefficients {
        let denominator = coefficient.denominator();
        let common = multiple.gcd(denominator, run)?;
        let (part, _) = denominator.divide_floor(&common, run)?;
        multiple = multiple.multiply(&part, run)?;
    }
    let mut result = Sparse::with_capacity(polynomial.width, polynomial.len());
    for index in 0..polynomial.len() {
        let coefficient = &polynomial.coefficients[index];
        let (factor, _) = multiple.divide_floor(coefficient.denominator(), run)?;
        result.push(
            polynomial.row(index),
            coefficient.numerator().multiply(&factor, run)?,
        );
    }
    Ok(result)
}

/// Residues of an integer polynomial, zeros dropped.
pub(crate) fn residues(polynomial: &Sparse<Integer>, modulus: Modulus) -> Sparse<u64> {
    let mut result = Sparse::with_capacity(polynomial.width, polynomial.len());
    for index in 0..polynomial.len() {
        let residue = remainder_u64(&polynomial.coefficients[index], modulus.value());
        if residue != 0 {
            result.push(polynomial.row(index), residue);
        }
    }
    result
}

pub(crate) fn to_integer(
    sparse: &Sparse<Integer>,
    order: MonomialOrder,
) -> MultivariateIntegerPolynomial {
    let mut terms = Vec::with_capacity(sparse.len());
    for index in 0..sparse.len() {
        terms.push((
            exponents(sparse.row(index)),
            sparse.coefficients[index].clone(),
        ));
    }
    MultivariateIntegerPolynomial::from_sorted_terms(sparse.width - 1, order, terms)
}

pub(crate) fn to_rational(
    sparse: &Sparse<Rational>,
    order: MonomialOrder,
    run: &Run,
) -> Result<MultivariateRationalPolynomial, PolynomialError> {
    let mut terms = Vec::with_capacity(sparse.len());
    for index in 0..sparse.len() {
        terms.push((
            exponents(sparse.row(index)),
            sparse.coefficients[index].clone(),
        ));
    }
    MultivariateRationalPolynomial::new(sparse.width - 1, order, terms, run)
}

/// An integer basis element made monic over the rationals.
pub(crate) fn monic(
    sparse: &Sparse<Integer>,
    order: MonomialOrder,
    run: &Run,
) -> Result<MultivariateRationalPolynomial, PolynomialError> {
    let leading = Rational::from_integer(sparse.coefficients[0].clone());
    let mut terms = Vec::with_capacity(sparse.len());
    for index in 0..sparse.len() {
        let value = Rational::from_integer(sparse.coefficients[index].clone());
        terms.push((exponents(sparse.row(index)), value.divide(&leading, run)?));
    }
    MultivariateRationalPolynomial::new(sparse.width - 1, order, terms, run)
}

pub(crate) fn residues_to_integer(
    sparse: &Sparse<u64>,
    order: MonomialOrder,
) -> MultivariateIntegerPolynomial {
    let mut terms = Vec::with_capacity(sparse.len());
    for index in 0..sparse.len() {
        terms.push((
            exponents(sparse.row(index)),
            Integer::from_u64(sparse.coefficients[index]),
        ));
    }
    MultivariateIntegerPolynomial::from_sorted_terms(sparse.width - 1, order, terms)
}
