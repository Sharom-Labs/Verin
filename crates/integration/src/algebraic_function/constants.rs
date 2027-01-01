//! Constants of an algebraic function as expressions: rationals, and
//! rational functions of letters.

use verin_algebraic_functions::parametric::Condition;
use verin_algebraic_functions::{
    BaseField, Field, ParameterField, ParameterFraction, RationalField,
};
use verin_kernel::{BuiltinFunction as B, Error, Expr, Rational};

use super::checked;
use crate::build::{Builder, parameter_polynomial};

/// A base field whose elements can be read from and written as expressions.
pub(super) trait Constants: BaseField {
    fn constant(&self, value: &Rational) -> Self::Element;

    fn letter_at(&self, index: usize) -> Result<Self::Element, Error>;

    /// The builder's parameters are the letters.
    fn expression(&self, builder: &Builder<'_, '_>, a: &Self::Element) -> Result<Expr, Error>;
}

impl Constants for RationalField<'_> {
    fn constant(&self, value: &Rational) -> Rational {
        value.clone()
    }

    fn letter_at(&self, _index: usize) -> Result<Rational, Error> {
        Err(crate::internal("a letter was read without letters"))
    }

    fn expression(&self, builder: &Builder<'_, '_>, a: &Rational) -> Result<Expr, Error> {
        builder.rational(a)
    }
}

impl Constants for ParameterField<'_> {
    fn constant(&self, value: &Rational) -> ParameterFraction {
        self.rational(value)
    }

    fn letter_at(&self, index: usize) -> Result<ParameterFraction, Error> {
        checked(self.letter(index))
    }

    fn expression(&self, builder: &Builder<'_, '_>, a: &ParameterFraction) -> Result<Expr, Error> {
        let above = parameter_polynomial(builder, a.numerator())?;
        if a.denominator() == self.one().denominator() {
            return Ok(above);
        }
        builder.divide(above, parameter_polynomial(builder, a.denominator())?)
    }
}

/// "At least one is not zero" as an expression.
pub(super) fn condition(builder: &Builder<'_, '_>, condition: &Condition) -> Result<Expr, Error> {
    let zero = builder.integer(0)?;
    let mut parts = Vec::with_capacity(condition.polynomials().len());
    for p in condition.polynomials() {
        let value = parameter_polynomial(builder, p)?;
        parts.push(builder.ctx.construct_builtin(B::NotEqual, &[value, zero])?);
    }
    match parts.as_slice() {
        [only] => Ok(*only),
        _ => builder.ctx.construct_builtin(B::Or, &parts),
    }
}
