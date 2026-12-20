//! Polynomial ideals in given variables: `groebner_basis`, `reduce`,
//! `is_in_ideal`, and `is_zero_dimensional`.
//!
//! Every symbol of the polynomials must be one of `variables` (no symbolic
//! coefficients yet). Coefficients are rationals, or integers modulo a
//! prime with `modulus=`. Results are built back as expanded polynomials:
//! over the rationals each basis element is a primitive integer polynomial
//! with a positive leading coefficient (as Mathematica prints them),
//! modulo `p` monic with residues in `-p/2..p/2`.

mod basis;
mod ideal;
mod reduce;

pub(crate) use basis::groebner_basis_operation;
pub(crate) use ideal::{is_in_ideal_operation, is_zero_dimensional_operation};
pub(crate) use reduce::reduce_operation;

use verin_kernel::{Ctx, Error, ErrorKind, Expr, Integer, Rational, Value};
use verin_number_theory::{Modulus, is_prime_u64, remainder_u64};
use verin_polynomials::{
    Monomial, MonomialOrder, MultivariateIntegerPolynomial, MultivariateRationalPolynomial,
};

use super::split_guards;
use crate::convert::{Builder, Generators, Mode, to_polynomials};
use crate::ring::imaginary_unit;

/// The order names, as the declarations spell them.
pub(crate) const ORDERS: [(&str, MonomialOrder); 3] = [
    ("lexicographic", MonomialOrder::Lexicographic),
    ("graded_lexicographic", MonomialOrder::GradedLexicographic),
    (
        "graded_reverse_lexicographic",
        MonomialOrder::GradedReverseLexicographic,
    ),
];

/// The code of an order in certificates: its position in [`ORDERS`].
pub(crate) fn order_code(order: MonomialOrder) -> i64 {
    ORDERS.iter().position(|&(_, o)| o == order).unwrap_or(0) as i64
}

pub(crate) fn invalid(operation: &str, parameter: &str, message: &str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.into(),
        },
        format!("{operation}: {message}"),
    )
}

/// A list of expressions.
pub(crate) fn expressions(
    operation: &str,
    parameter: &str,
    value: &Value,
) -> Result<Vec<Expr>, Error> {
    let Value::List(items) = value else {
        return Err(invalid(
            operation,
            parameter,
            "expected a list of expressions",
        ));
    };
    let mut result = Vec::with_capacity(items.len());
    for item in items {
        let Value::Expr(e) = item else {
            return Err(invalid(
                operation,
                parameter,
                "expected a list of expressions",
            ));
        };
        result.push(*e);
    }
    Ok(result)
}

pub(crate) fn order(operation: &str, value: &Value) -> Result<MonomialOrder, Error> {
    let Value::Text(name) = value else {
        return Err(invalid(
            operation,
            "order",
            "expected the name of a monomial order",
        ));
    };
    match ORDERS.iter().find(|(n, _)| n == name) {
        Some(&(_, order)) => Ok(order),
        None => Err(invalid(
            operation,
            "order",
            &format!(
                "'{name}' is not a monomial order; the orders are 'lexicographic', 'graded_lexicographic', and 'graded_reverse_lexicographic'"
            ),
        )),
    }
}

/// `None` for the rationals; a prime below 2^64 otherwise.
pub(crate) fn modulus(operation: &str, value: &Value) -> Result<Option<Modulus>, Error> {
    match value {
        Value::Nothing => Ok(None),
        Value::Integer(n) => {
            let prime = n
                .to_i64()
                .filter(|&n| n > 1)
                .map(|n| n as u64)
                .filter(|&n| is_prime_u64(n));
            match prime.and_then(Modulus::new) {
                Some(modulus) => Ok(Some(modulus)),
                None => Err(invalid(
                    operation,
                    "modulus",
                    "the modulus must be a prime below 2^63",
                )),
            }
        }
        _ => Err(invalid(operation, "modulus", "expected a prime or nothing")),
    }
}

/// Polynomials read in the caller's variables.
pub(crate) struct Ideal {
    pub generators: Generators,
    /// For each variable (in the caller's order), its generator index.
    pub indices: Vec<usize>,
    pub order: MonomialOrder,
    pub guards: Vec<Expr>,
    /// The polynomials, exponents in the caller's variable order.
    pub polynomials: Vec<MultivariateRationalPolynomial>,
}

impl Ideal {
    /// Reads `expressions` as polynomials in `variables` (in that order,
    /// the first the largest under lexicographic order).
    pub fn read(
        ctx: &Ctx<'_>,
        operation: &str,
        expressions: &[Expr],
        variables: &[Expr],
        order: MonomialOrder,
    ) -> Result<Ideal, Error> {
        let mut values = Vec::with_capacity(expressions.len() + variables.len());
        let mut guards = Vec::new();
        for &e in expressions {
            let (value, conditions) = split_guards(ctx, e)?;
            values.push(value);
            guards.extend(conditions);
        }
        let count = values.len();
        values.extend_from_slice(variables);
        let generators = Generators::of(ctx, &values, Mode::Strict)?;
        if imaginary_unit(ctx, &generators)?.is_some() {
            return Err(Error::new(
                ErrorKind::NotPolynomial,
                format!("{operation} needs rational coefficients; I is not supported yet"),
            ));
        }
        let mut indices = Vec::with_capacity(variables.len());
        for &variable in variables {
            let index = generators
                .index_of(variable)
                .ok_or_else(crate::operations::degree::not_a_variable)?;
            if indices.contains(&index) {
                return Err(invalid(
                    operation,
                    "variables",
                    "a list of distinct variables (a variable is repeated)",
                ));
            }
            indices.push(index);
        }
        if indices.len() != generators.count() {
            return Err(Error::new(
                ErrorKind::NotPolynomial,
                format!(
                    "{operation} needs polynomials in the listed variables only: list every symbol in variables (symbolic coefficients are not supported yet)"
                ),
            ));
        }
        let read = to_polynomials(ctx, &generators, &values[..count])?;
        let mut polynomials = Vec::with_capacity(read.len());
        for polynomial in &read {
            polynomials.push(permute(ctx, polynomial, &indices, order)?);
        }
        Ok(Ideal {
            generators,
            indices,
            order,
            guards,
            polynomials,
        })
    }

    /// The polynomials as primitive integer polynomials (same ideal).
    pub fn integer_polynomials(
        &self,
        ctx: &Ctx<'_>,
    ) -> Result<Vec<MultivariateIntegerPolynomial>, Error> {
        let mut result = Vec::with_capacity(self.polynomials.len());
        for polynomial in &self.polynomials {
            result.push(cleared(ctx, polynomial)?);
        }
        Ok(result)
    }

    /// A rational polynomial in the caller's variables as an expression.
    pub fn rational_expression(
        &self,
        builder: &mut Builder<'_, '_>,
        polynomial: &MultivariateRationalPolynomial,
    ) -> Result<Expr, Error> {
        let back = permute_back(builder.ctx(), polynomial, &self.indices)?;
        builder.rational(&back)
    }

    /// An integer polynomial in the caller's variables as an expression;
    /// modulo `p`, residues are made balanced first.
    pub fn integer_expression(
        &self,
        builder: &mut Builder<'_, '_>,
        polynomial: &MultivariateIntegerPolynomial,
        modulus: Option<Modulus>,
    ) -> Result<Expr, Error> {
        let count = self.indices.len();
        let mut terms = Vec::with_capacity(polynomial.terms().len());
        for (monomial, coefficient) in polynomial.terms() {
            let mut exponents = vec![0; count];
            for (position, &index) in self.indices.iter().enumerate() {
                exponents[index] = monomial.exponents()[position];
            }
            let coefficient = match modulus {
                Some(modulus) => balanced(coefficient, modulus),
                None => coefficient.clone(),
            };
            terms.push((Monomial::new(exponents), coefficient));
        }
        let back = MultivariateIntegerPolynomial::new(count, MonomialOrder::Lexicographic, terms)
            .map_err(crate::error::from_polynomial)?;
        builder.integer(&Rational::ONE, &back)
    }
}

/// A residue in `0..p` moved to `-p/2..p/2`.
fn balanced(residue: &Integer, modulus: Modulus) -> Integer {
    let value = residue.to_i128().unwrap_or(0);
    let p = i128::from(modulus.value());
    Integer::from_i128(if 2 * value > p { value - p } else { value })
}

/// `polynomial` (exponents by generator index) with exponents in the
/// caller's variable order and sorted by `order`.
fn permute(
    ctx: &Ctx<'_>,
    polynomial: &MultivariateRationalPolynomial,
    indices: &[usize],
    order: MonomialOrder,
) -> Result<MultivariateRationalPolynomial, Error> {
    let mut terms = Vec::with_capacity(polynomial.terms().len());
    for (monomial, coefficient) in polynomial.terms() {
        let exponents: Vec<u32> = indices
            .iter()
            .map(|&index| monomial.exponents()[index])
            .collect();
        terms.push((Monomial::new(exponents), coefficient.clone()));
    }
    MultivariateRationalPolynomial::new(indices.len(), order, terms, ctx.run())
        .map_err(crate::error::from_polynomial)
}

fn permute_back(
    ctx: &Ctx<'_>,
    polynomial: &MultivariateRationalPolynomial,
    indices: &[usize],
) -> Result<MultivariateRationalPolynomial, Error> {
    let count = indices.len();
    let mut terms = Vec::with_capacity(polynomial.terms().len());
    for (monomial, coefficient) in polynomial.terms() {
        let mut exponents = vec![0; count];
        for (position, &index) in indices.iter().enumerate() {
            exponents[index] = monomial.exponents()[position];
        }
        terms.push((Monomial::new(exponents), coefficient.clone()));
    }
    MultivariateRationalPolynomial::new(count, MonomialOrder::Lexicographic, terms, ctx.run())
        .map_err(crate::error::from_polynomial)
}

/// The polynomial times the least common multiple of its denominators.
fn cleared(
    ctx: &Ctx<'_>,
    polynomial: &MultivariateRationalPolynomial,
) -> Result<MultivariateIntegerPolynomial, Error> {
    Ok(cleared_with_factor(ctx, polynomial)?.0)
}

/// Interpret each rational coefficient in the requested field, not just a
/// scaled associate of the polynomial. Ordered division depends on the
/// original dividend's scale; ideals also require every denominator to be a unit.
pub(crate) fn modular_polynomial(
    ctx: &Ctx<'_>,
    polynomial: &MultivariateRationalPolynomial,
    modulus: Modulus,
) -> Result<MultivariateIntegerPolynomial, Error> {
    let mut terms = Vec::with_capacity(polynomial.terms().len());
    for (monomial, coefficient) in polynomial.terms() {
        ctx.check()?;
        let residue = |n| remainder_u64(n, modulus.value());
        let value = if coefficient.is_integer() {
            residue(coefficient.numerator())
        } else {
            modulus
                .divide(
                    residue(coefficient.numerator()),
                    residue(coefficient.denominator()),
                )
                .ok_or_else(|| {
                    Error::new(
                        ErrorKind::InvalidArgument {
                            parameter: "modulus".into(),
                        },
                        "a coefficient denominator is not invertible modulo the modulus",
                    )
                })?
        };
        if value != 0 {
            terms.push((monomial.clone(), Integer::from_u64(value)));
        }
    }
    MultivariateIntegerPolynomial::new(polynomial.variable_count(), polynomial.order(), terms)
        .map_err(crate::error::from_polynomial)
}

/// [`cleared`] and the factor it multiplied by.
pub(crate) fn cleared_with_factor(
    ctx: &Ctx<'_>,
    polynomial: &MultivariateRationalPolynomial,
) -> Result<(MultivariateIntegerPolynomial, Integer), Error> {
    let run = ctx.run();
    let mut multiple = Integer::ONE;
    for (_, coefficient) in polynomial.terms() {
        let denominator = coefficient.denominator();
        let common = multiple.gcd(denominator, run)?;
        let (part, _) = denominator.divide_floor(&common, run)?;
        multiple = multiple.multiply(&part, run)?;
    }
    let mut terms = Vec::with_capacity(polynomial.terms().len());
    for (monomial, coefficient) in polynomial.terms() {
        let (factor, _) = multiple.divide_floor(coefficient.denominator(), run)?;
        terms.push((
            monomial.clone(),
            coefficient.numerator().multiply(&factor, run)?,
        ));
    }
    let result =
        MultivariateIntegerPolynomial::new(polynomial.variable_count(), polynomial.order(), terms)
            .map_err(crate::error::from_polynomial)?;
    Ok((result, multiple))
}
