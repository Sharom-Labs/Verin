//! Operations on polynomials in a main variable, the other generators
//! being coefficients: `pseudo_remainder`, `subresultants`, `resultant`,
//! and `discriminant`.
//!
//! Each argument is read over the rationals as `c * P` with `c > 0` and `P`
//! a primitive integer polynomial; the core computes on `P`, and the
//! constants come back by homogeneity (the results are determinants or
//! polynomial identities in the coefficients). `I` is read as a generator
//! reduced by `I**2 = -1`: every result is a polynomial identity or a
//! determinant over the integers in it, so substituting `I` afterwards
//! gives the result over the Gaussian rationals.

mod eliminant;
mod remainder;

pub(crate) use eliminant::{discriminant_operation, resultant_operation};
pub(crate) use remainder::{pseudo_remainder_operation, subresultants_operation};

use cedar_kernel::{Ctx, Error, ErrorKind, Expr, Rational};
use cedar_polynomials::{MonomialOrder, MultivariateRationalPolynomial as RationalPolynomial};

use super::split_guards;
use crate::convert::{Generators, Mode, to_expression, to_polynomial};
use crate::error::from_polynomial;
use crate::ring::{IntegerPolynomial, imaginary_unit, primitive_form, reduce, to_rational};

/// The arguments read in a main variable.
pub(crate) struct Reading {
    generators: Generators,
    /// The main variable's generator index.
    variable: usize,
    /// The index of the generator `I`, if present.
    imaginary: Option<usize>,
    /// The arguments' guards, to keep on the result.
    pub guards: Vec<Expr>,
    /// Each argument as `(c, P)`.
    pub parts: Vec<(Rational, IntegerPolynomial)>,
}

impl Reading {
    pub fn new(ctx: &Ctx<'_>, expressions: &[Expr], variable: Expr) -> Result<Reading, Error> {
        let mut values = Vec::with_capacity(expressions.len() + 1);
        let mut guards = Vec::new();
        for &e in expressions {
            let (value, conditions) = split_guards(ctx, e)?;
            values.push(value);
            guards.extend(conditions);
        }
        let mut all = values.clone();
        all.push(variable);
        let generators = Generators::of(ctx, &all, Mode::Strict)?;
        let imaginary = imaginary_unit(ctx, &generators)?;
        let index = variable_index(ctx, &generators, variable)?
            .filter(|&index| Some(index) != imaginary)
            .ok_or_else(|| {
                Error::new(
                    ErrorKind::InvalidArgument {
                        parameter: "variable".into(),
                    },
                    "variable must be a symbol or another indeterminate, such as x or sin(y), that the arguments use only to nonnegative integer powers",
                )
            })?;
        let mut parts = Vec::with_capacity(values.len());
        for value in values {
            let mut polynomial = to_polynomial(ctx, &generators, value)?;
            if let Some(imaginary) = imaginary {
                polynomial = reduce(ctx, &polynomial, imaginary)?;
            }
            parts.push(primitive_form(ctx, &polynomial)?);
        }
        Ok(Reading {
            generators,
            variable: index,
            imaginary,
            guards,
            parts,
        })
    }

    pub fn generators(&self) -> &Generators {
        &self.generators
    }

    pub fn variable(&self) -> usize {
        self.variable
    }

    /// The degree of `polynomial` in the main variable; `None` for zero.
    pub fn degree(&self, polynomial: &IntegerPolynomial) -> Option<usize> {
        polynomial
            .terms()
            .iter()
            .map(|(monomial, _)| monomial.exponents()[self.variable] as usize)
            .max()
    }

    /// `scale * polynomial` as an expression, with `I**2` reduced.
    pub fn expression(
        &self,
        ctx: &Ctx<'_>,
        scale: &Rational,
        polynomial: &IntegerPolynomial,
    ) -> Result<Expr, Error> {
        let rational = self.rational(ctx, scale, polynomial)?;
        to_expression(ctx, &self.generators, &rational)
    }

    /// `scale * polynomial` over the rationals, with `I**2` reduced.
    pub fn rational(
        &self,
        ctx: &Ctx<'_>,
        scale: &Rational,
        polynomial: &IntegerPolynomial,
    ) -> Result<RationalPolynomial, Error> {
        let count = polynomial.variable_count();
        let mut rational = to_rational(ctx, polynomial)?;
        if *scale != Rational::ONE {
            let constant =
                RationalPolynomial::constant(count, MonomialOrder::Lexicographic, scale.clone());
            rational = rational
                .multiply(&constant, ctx.run())
                .map_err(from_polynomial)?;
        }
        if let Some(imaginary) = self.imaginary {
            rational = reduce(ctx, &rational, imaginary)?;
        }
        Ok(rational)
    }

    /// Whether `I` is a generator.
    pub fn has_imaginary_unit(&self) -> bool {
        self.imaginary.is_some()
    }
}

/// The generator `variable` reads as, when it reads as exactly one
/// generator to the first power.
fn variable_index(
    ctx: &Ctx<'_>,
    generators: &Generators,
    variable: Expr,
) -> Result<Option<usize>, Error> {
    let polynomial = to_polynomial(ctx, generators, variable)?;
    let [(monomial, coefficient)] = polynomial.terms() else {
        return Ok(None);
    };
    if *coefficient != Rational::ONE || monomial.total_degree() != 1 {
        return Ok(None);
    }
    Ok(monomial
        .exponents()
        .iter()
        .position(|&exponent| exponent == 1))
}

/// `value ** exponent` for a rational constant.
pub(crate) fn power(ctx: &Ctx<'_>, value: &Rational, exponent: usize) -> Result<Rational, Error> {
    let exponent =
        i64::try_from(exponent).map_err(|_| crate::error::internal("degree overflow"))?;
    Ok(value.power(exponent, ctx.run())?)
}
