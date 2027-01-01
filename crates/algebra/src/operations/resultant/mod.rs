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

use verin_kernel::{Ctx, Error, Expr, Rational};
use verin_polynomials::{MonomialOrder, MultivariateRationalPolynomial as RationalPolynomial};

use super::{split_guards, with_guards};
use crate::convert::{Builder, Generators, Mode, read_primitive, to_polynomials};
use crate::error::from_polynomial;
use crate::ring::{
    IntegerPolynomial, NumericRoot, numeric_roots, primitive_form, reduce_roots, to_rational,
};

/// The arguments read in a main variable.
pub(crate) struct Reading {
    generators: Generators,
    /// The main variable's generator index.
    variable: usize,
    /// The generators that are numeric roots (`I`, `√2`), reduced by
    /// their relations so that degrees are the values' degrees.
    roots: Vec<NumericRoot>,
    /// The arguments' guards, to keep on the result.
    guards: Vec<Expr>,
    /// Each argument as `(c, P)`.
    pub parts: Vec<(Rational, IntegerPolynomial)>,
}

impl Reading {
    pub fn new(
        ctx: &Ctx<'_>,
        operation: &str,
        expressions: &[Expr],
        variable: Expr,
    ) -> Result<Reading, Error> {
        let mut values = Vec::with_capacity(expressions.len() + 1);
        let mut guards = Vec::new();
        for &e in expressions {
            let (value, conditions) = split_guards(ctx, e)?;
            values.push(value);
            guards.extend(conditions);
        }
        let mut all = values.clone();
        all.push(variable);
        let generators = Generators::of(ctx, &all, Mode::NumericRoots)?;
        let roots = numeric_roots(ctx, &generators)?;
        let index = generators
            .index_of(variable)
            .filter(|&index| !roots.iter().any(|root| root.index == index))
            .ok_or_else(crate::operations::degree::not_a_variable)?;
        generators.check_independent(ctx, &[index], &[variable], operation)?;
        let parts = if roots.is_empty() {
            read_primitive(ctx, &generators, &values)?
        } else {
            let mut parts = Vec::with_capacity(values.len());
            for polynomial in to_polynomials(ctx, &generators, &values)? {
                parts.push(primitive_form(
                    ctx,
                    &reduce_roots(ctx, polynomial, &roots)?,
                )?);
            }
            parts
        };
        Ok(Reading {
            generators,
            variable: index,
            roots,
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

    /// `scale * polynomial` as an expression, with numeric roots reduced.
    pub fn expression(
        &self,
        ctx: &Ctx<'_>,
        scale: &Rational,
        polynomial: &IntegerPolynomial,
    ) -> Result<Expr, Error> {
        self.expression_with(&mut Builder::new(ctx, &self.generators)?, scale, polynomial)
    }

    /// [`expression`](Self::expression) with a builder shared by several
    /// results.
    pub fn expression_with(
        &self,
        builder: &mut Builder<'_, '_>,
        scale: &Rational,
        polynomial: &IntegerPolynomial,
    ) -> Result<Expr, Error> {
        if self.roots.is_empty() {
            return builder.integer(scale, polynomial);
        }
        let rational = self.rational(builder.ctx(), scale, polynomial)?;
        builder.rational(&rational)
    }

    /// `scale * polynomial` over the rationals, with numeric roots reduced.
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
        reduce_roots(ctx, rational, &self.roots)
    }

    /// `value`, a result, under the arguments' guards and the conditions of
    /// the generators it no longer contains: `discriminant(x + log(y), x)`
    /// is 1 only where `log(y)` is defined.
    pub fn guarded(&self, ctx: &Ctx<'_>, value: Expr) -> Result<Expr, Error> {
        let mut guards = self.guards.clone();
        guards.extend(verin_core_functions::generator_guards(
            ctx,
            &self.generators.expressions,
            &[value],
        )?);
        with_guards(ctx, value, &guards)
    }

    /// Whether a numeric root (`I`, `√2`) is a generator.
    pub fn has_numeric_roots(&self) -> bool {
        !self.roots.is_empty()
    }
}

/// `value ** exponent` for a rational constant.
pub(crate) fn power(ctx: &Ctx<'_>, value: &Rational, exponent: usize) -> Result<Rational, Error> {
    let exponent =
        i64::try_from(exponent).map_err(|_| crate::error::internal("degree overflow"))?;
    Ok(value.power(exponent, ctx.run())?)
}
