//! Field elements as expressions.

use cedar_kernel::{Error, Expr, Integer, Rational};
use cedar_polynomials::MultivariateIntegerPolynomial;

use super::Builder;
use crate::field::{Field, ParameterField, ParameterFraction, RationalField};
use crate::polynomial::Polynomial;
use crate::rational::Factoring;

pub(crate) trait Expressible: Factoring {
    fn expression(&self, builder: &Builder<'_, '_>, a: &Self::Element) -> Result<Expr, Error>;

    /// The rational value of a constant element.
    fn rational_value(&self, a: &Self::Element) -> Option<Rational>;

    /// The coefficients of `p` as rationals, when all are.
    fn rational_coefficients(&self, p: &Polynomial<Self::Element>) -> Option<Vec<Rational>> {
        p.coefficients()
            .iter()
            .map(|c| self.rational_value(c))
            .collect()
    }
}

impl Expressible for RationalField<'_, '_> {
    fn expression(&self, builder: &Builder<'_, '_>, a: &Rational) -> Result<Expr, Error> {
        builder.rational(a)
    }

    fn rational_value(&self, a: &Rational) -> Option<Rational> {
        Some(a.clone())
    }
}

impl Expressible for ParameterField<'_, '_> {
    fn expression(&self, builder: &Builder<'_, '_>, a: &ParameterFraction) -> Result<Expr, Error> {
        let numerator = parameter_polynomial(builder, &a.numerator)?;
        if self.is_one(&ParameterFraction {
            numerator: a.denominator.clone(),
            denominator: self.one().denominator,
        }) {
            return Ok(numerator);
        }
        let denominator = parameter_polynomial(builder, &a.denominator)?;
        builder.divide(numerator, denominator)
    }

    fn rational_value(&self, a: &ParameterFraction) -> Option<Rational> {
        self.as_rational(a)
    }
}

/// A polynomial in the parameters as an expression.
pub(crate) fn parameter_polynomial(
    builder: &Builder<'_, '_>,
    p: &MultivariateIntegerPolynomial,
) -> Result<Expr, Error> {
    let mut terms = Vec::with_capacity(p.terms().len());
    for (monomial, value) in p.terms() {
        let mut factors = vec![builder.ctx.integer(value.clone())?];
        for (index, &exponent) in monomial.exponents().iter().enumerate() {
            if exponent == 0 {
                continue;
            }
            let parameter = builder.parameters[index];
            factors.push(if exponent == 1 {
                parameter
            } else {
                builder.ctx.power(
                    parameter,
                    builder
                        .ctx
                        .integer(Integer::from_i64(i64::from(exponent)))?,
                )?
            });
        }
        terms.push(builder.multiply(&factors)?);
    }
    builder.add(&terms)
}
