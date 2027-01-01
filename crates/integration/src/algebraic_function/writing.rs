//! An integral of an algebraic function as an expression with principal
//! roots, and the conditions of its logarithms.
//!
//! Along a real variable, with real constants or an imaginary quadratic
//! field of them, the logarithms are written in real form. That form needs
//! real roots, so it is guarded by `radicand > 0` for every root.
//! Otherwise the logarithms are complex and principal. The guards of the
//! derivative (branch cuts, zeros of denominators) are added by the caller.

use verin_algebraic_functions::{
    ElementaryIntegral, Fraction, NumberField, Polynomial, RationalField, real_logarithms,
};
use verin_kernel::{BuiltinFunction as B, Error, Expr, Integer, Rational};

use super::checked;
use super::reading::Reading;
use crate::build::Builder;
use crate::dependence::Dependence;
use crate::operation::Integrator;

/// `None` when the part without roots has no expression.
pub(super) fn expression(
    integrator: &Integrator<'_, '_>,
    k: &RationalField<'_>,
    reading: &Reading,
    integral: &ElementaryIntegral<'_>,
) -> Result<Option<Expr>, Error> {
    let ctx = integrator.ctx;
    let builder = integrator.builder(Vec::new())?;
    let writer = Writer {
        monomials: monomials(&builder, reading)?,
        builder: &builder,
    };
    let over_rationals = |c: &Rational| builder.rational(c);
    let mut terms = vec![writer.element(&integral.algebraic, &over_rationals)?];
    if !integral.rational.is_zero() {
        let rest = writer.fraction(&integral.rational, &over_rationals)?;
        let dependence = Dependence::new(builder.variable);
        let Some(value) = integrator.rational(rest, &dependence, Vec::new(), 1, false)? else {
            return Ok(None);
        };
        terms.push(value);
    }
    if integral.logarithms.is_empty() {
        return builder.add(&terms).map(Some);
    }
    let in_real_form = if builder.real {
        checked(real_logarithms(k, &reading.integrand, integral))?
    } else {
        None
    };
    let real = if let Some(form) = in_real_form {
        let scale = builder.square_root(builder.rational(&form.radicand)?)?;
        for (coefficient, argument) in &form.logarithms {
            let argument = writer.element(argument, &over_rationals)?;
            terms.push(builder.multiply(&[
                builder.rational(coefficient)?,
                builder.logarithm(argument, true)?,
            ])?);
        }
        for term in &form.arctangents {
            let ratio = builder.divide(
                writer.element(&term.numerator, &over_rationals)?,
                writer.element(&term.denominator, &over_rationals)?,
            )?;
            let argument = builder.multiply(&[scale, ratio])?;
            terms.push(builder.multiply(&[
                builder.rational(&term.coefficient)?,
                scale,
                builder.function("arctan", argument)?,
            ])?);
        }
        true
    } else {
        let (generator, all_real) = generator(&builder, k, &integral.constants)?;
        let real = builder.real && all_real;
        let constant = |c: &Polynomial<Rational>| {
            let mut coefficients = Vec::with_capacity(c.coefficients().len());
            for entry in c.coefficients() {
                coefficients.push(builder.rational(entry)?);
            }
            builder.polynomial_at(&coefficients, generator)
        };
        for term in &integral.logarithms {
            let argument = writer.element(&term.argument, &constant)?;
            terms.push(builder.multiply(&[
                constant(&term.coefficient)?,
                builder.logarithm(argument, real)?,
            ])?);
        }
        real
    };
    let sum = builder.add(&terms)?;
    if !real {
        return Ok(Some(sum));
    }
    let mut conditions = Vec::with_capacity(reading.roots.len());
    for root in &reading.roots {
        conditions.push(ctx.construct_builtin(B::Greater, &[root.base, builder.integer(0)?])?);
    }
    ctx.guarded(sum, &conditions).map(Some)
}

/// The products of principal powers that the coordinates belong to.
fn monomials(builder: &Builder<'_, '_>, reading: &Reading) -> Result<Vec<Expr>, Error> {
    let count: usize = reading.roots.iter().map(|root| root.index).product();
    let mut result = Vec::with_capacity(count);
    for monomial in 0..count {
        let mut factors = Vec::new();
        let mut rest = monomial;
        for root in &reading.roots {
            let power = rest % root.index;
            rest /= root.index;
            if power != 0 {
                let exponent = Rational::new(
                    Integer::from_u64(power as u64),
                    Integer::from_u64(root.index as u64),
                    builder.ctx.run(),
                )?;
                let exponent = builder.rational(&exponent)?;
                factors.push(builder.ctx.power(root.base, exponent)?);
            }
        }
        result.push(builder.multiply(&factors)?);
    }
    Ok(result)
}

/// A root of the modulus of the constants, and whether it is real. The
/// constants are a splitting field, so then all of its roots are.
fn generator(
    builder: &Builder<'_, '_>,
    k: &RationalField<'_>,
    constants: &NumberField<'_>,
) -> Result<(Expr, bool), Error> {
    let ctx = builder.ctx;
    let modulus = constants.modulus();
    let coefficients = modulus.coefficients();
    match constants.degree() {
        1 => Ok((builder.rational(&modulus.coefficient(k, 0).negate())?, true)),
        2 => {
            // s² + p s + q: −p/2 + √(p²/4 − q).
            let run = ctx.run();
            let half = Rational::new(Integer::ONE, Integer::from_i64(2), run)?;
            let center = coefficients[1].multiply(&half, run)?.negate();
            let radicand = center
                .multiply(&center, run)?
                .subtract(&coefficients[0], run)?;
            let root = builder.square_root(builder.rational(&radicand)?)?;
            let value = builder.add(&[builder.rational(&center)?, root])?;
            Ok((value, radicand.signum() > 0))
        }
        _ => {
            let function = ctx
                .registry()
                .function("root")
                .ok_or_else(|| crate::internal("the root function is not registered"))?;
            let mut body = Vec::with_capacity(coefficients.len());
            for c in coefficients {
                body.push(builder.rational(c)?);
            }
            let slot = ctx.slot(0)?;
            let lambda = ctx.lambda(1, builder.polynomial_at(&body, slot)?)?;
            // Real roots come first in the order of `root`.
            let value = ctx.construct(function, &[lambda, builder.integer(0)?])?;
            let (_, primitive) = verin_polynomials::RationalPolynomial::new(coefficients.to_vec())
                .content_and_primitive_part(ctx.run())
                .map_err(crate::polynomial_error)?;
            let real = primitive
                .real_root_count(None, None, ctx.run())
                .map_err(crate::polynomial_error)?
                .ok_or_else(|| crate::internal("unbounded Sturm count has no endpoints"))?;
            Ok((value, real > 0))
        }
    }
}

struct Writer<'b, 'c, 'w> {
    builder: &'b Builder<'c, 'w>,
    monomials: Vec<Expr>,
}

impl Writer<'_, '_, '_> {
    fn element<E: Clone + PartialEq + std::fmt::Debug>(
        &self,
        coordinates: &[Fraction<E>],
        constant: &impl Fn(&E) -> Result<Expr, Error>,
    ) -> Result<Expr, Error> {
        let mut terms = Vec::new();
        for (c, &monomial) in coordinates.iter().zip(&self.monomials) {
            if !c.is_zero() {
                let coefficient = self.fraction(c, constant)?;
                terms.push(self.builder.multiply(&[coefficient, monomial])?);
            }
        }
        self.builder.add(&terms)
    }

    fn fraction<E: Clone + PartialEq + std::fmt::Debug>(
        &self,
        c: &Fraction<E>,
        constant: &impl Fn(&E) -> Result<Expr, Error>,
    ) -> Result<Expr, Error> {
        let numerator = self.polynomial(c.numerator(), constant)?;
        if c.denominator().is_constant() {
            // Monic, so 1.
            return Ok(numerator);
        }
        self.builder
            .divide(numerator, self.polynomial(c.denominator(), constant)?)
    }

    fn polynomial<E: Clone + PartialEq + std::fmt::Debug>(
        &self,
        p: &Polynomial<E>,
        constant: &impl Fn(&E) -> Result<Expr, Error>,
    ) -> Result<Expr, Error> {
        let mut coefficients = Vec::with_capacity(p.coefficients().len());
        for c in p.coefficients() {
            coefficients.push(constant(c)?);
        }
        self.builder
            .polynomial_at(&coefficients, self.builder.variable)
    }
}
