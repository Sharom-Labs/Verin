//! An integral of an algebraic function as an expression with principal
//! roots, and the conditions of its logarithms.
//!
//! Along a real variable and with real letters, the logarithms are written
//! in real form when their constants are real or have a real form. That form
//! needs real roots, so it is guarded by `radicand > 0` for every root.
//! Otherwise the logarithms are complex and principal. The guards of the
//! derivative (branch cuts, zeros of denominators) are added by the caller.

use verin_algebraic_functions::{
    AlgebraicExtension, ElementaryIntegral, Field, Fraction, Polynomial, RealLogarithms,
};
use verin_kernel::{BuiltinFunction as B, Error, Expr, Integer, Rational};
use verin_polynomials::RationalPolynomial;

use super::checked;
use super::constants::Constants;
use super::reading::Survey;
use crate::build::Builder;
use crate::dependence::Dependence;
use crate::operation::Integrator;

/// `None` when the part without roots has no expression. `real_form` is
/// that of the logarithms, if they have one.
pub(super) fn expression<K: Constants>(
    integrator: &Integrator<'_, '_>,
    k: &K,
    survey: &Survey,
    integral: &ElementaryIntegral<K>,
    real_form: Option<&RealLogarithms<K>>,
) -> Result<Option<Expr>, Error> {
    let ctx = integrator.ctx;
    let builder = integrator.builder(survey.letters.clone())?;
    let writer = Writer {
        monomials: monomials(&builder, survey)?,
        builder: &builder,
    };
    let over_base = |c: &K::Element| k.expression(&builder, c);
    let mut terms = vec![writer.element(&integral.algebraic, &over_base)?];
    if !integral.rational.is_zero() {
        let rest = writer.fraction(&integral.rational, &over_base)?;
        let dependence = Dependence::new(builder.variable);
        let letters = survey.letters.clone();
        let Some(value) = integrator.rational(rest, &dependence, letters, 1, false)? else {
            return Ok(None);
        };
        terms.push(value);
    }
    if integral.logarithms.is_empty() {
        return builder.add(&terms).map(Some);
    }
    let real = match real_form.filter(|_| builder.real) {
        Some(form) => {
            writer.real_form(k, form, &mut terms)?;
            true
        }
        None => {
            let Some((generator, all_real)) = generator(&builder, k, &integral.constants)? else {
                return Ok(None);
            };
            let real = builder.real && all_real;
            let constant = |c: &Polynomial<K::Element>| {
                let mut coefficients = Vec::with_capacity(c.coefficients().len());
                for entry in c.coefficients() {
                    coefficients.push(k.expression(&builder, entry)?);
                }
                builder.polynomial_at(&coefficients, generator)
            };
            for term in &integral.logarithms {
                let argument = primitive(k, &integral.constants, &term.argument)?;
                let argument = writer.element(&argument, &constant)?;
                terms.push(builder.multiply(&[
                    constant(&term.coefficient)?,
                    builder.logarithm(argument, real)?,
                ])?);
            }
            real
        }
    };
    let sum = builder.add(&terms)?;
    if !real {
        return Ok(Some(sum));
    }
    let mut conditions = Vec::with_capacity(survey.roots.len());
    for root in &survey.roots {
        conditions.push(ctx.construct_builtin(B::Greater, &[root.base, builder.integer(0)?])?);
    }
    ctx.guarded(sum, &conditions).map(Some)
}

/// The products of principal powers that the coordinates belong to.
fn monomials(builder: &Builder<'_, '_>, reading: &Survey) -> Result<Vec<Expr>, Error> {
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

/// A positive multiple with coprime integers as coefficients, if they are
/// rational. This changes the logarithm by a constant.
fn primitive<K: Constants>(
    k: &K,
    constants: &AlgebraicExtension<K>,
    argument: &[Fraction<Polynomial<K::Element>>],
) -> Result<Vec<Fraction<Polynomial<K::Element>>>, Error> {
    let run = constants.run();
    let (mut above, mut below) = (Integer::ZERO, Integer::ONE);
    for entry in argument {
        for c in entry.numerator().coefficients() {
            for part in c.coefficients() {
                let Some(value) = k.as_rational(part) else {
                    return Ok(argument.to_vec());
                };
                above = above.gcd(value.numerator(), run)?;
                let common = below.gcd(value.denominator(), run)?;
                let (rest, _) = value.denominator().divide_floor(&common, run)?;
                below = below.multiply(&rest, run)?;
            }
        }
    }
    if above.is_zero() {
        return Ok(argument.to_vec());
    }
    let factor = Polynomial::constant(k, k.constant(&Rational::new(below, above, run)?));
    argument
        .iter()
        .map(|entry| checked(entry.scale(&factor, constants)))
        .collect()
}

/// A root of the modulus of the constants, and whether it is known to be
/// real. The constants are a splitting field, so without letters all roots
/// are real if one is. With letters a root of degree above 1 depends on
/// their signs, and nothing is claimed. `None` for a root of degree above 2
/// of a polynomial with letters, which has no expression.
fn generator<K: Constants>(
    builder: &Builder<'_, '_>,
    k: &K,
    constants: &AlgebraicExtension<K>,
) -> Result<Option<(Expr, bool)>, Error> {
    let modulus = constants.modulus();
    let half = k.constant(&Rational::new(
        Integer::ONE,
        Integer::from_i64(2),
        builder.ctx.run(),
    )?);
    match constants.degree() {
        1 => {
            let value = checked(k.negate(&modulus.coefficient(k, 0)))?;
            Ok(Some((k.expression(builder, &value)?, true)))
        }
        2 => {
            // s² + p s + q: −p/2 + √(p²/4 − q).
            let center = checked(k.multiply(&modulus.coefficient(k, 1), &half))?;
            let radicand = checked(k.multiply(&center, &center))?;
            let radicand = checked(k.subtract(&radicand, &modulus.coefficient(k, 0)))?;
            let root = builder.square_root(k.expression(builder, &radicand)?)?;
            let center = checked(k.negate(&center))?;
            let value = builder.add(&[k.expression(builder, &center)?, root])?;
            let positive = k
                .as_rational(&radicand)
                .is_some_and(|value| value.signum() > 0);
            Ok(Some((value, positive)))
        }
        _ => {
            let coefficients: Option<Vec<Rational>> = modulus
                .coefficients()
                .iter()
                .map(|c| k.as_rational(c))
                .collect();
            match coefficients {
                Some(coefficients) => root(builder, coefficients, 0).map(Some),
                None => Ok(None),
            }
        }
    }
}

/// The root of a polynomial at `index`, and whether it is real. Real roots
/// come first, ascending.
pub(super) fn root(
    builder: &Builder<'_, '_>,
    coefficients: Vec<Rational>,
    index: usize,
) -> Result<(Expr, bool), Error> {
    let ctx = builder.ctx;
    let function = ctx
        .registry()
        .function("root")
        .ok_or_else(|| crate::internal("the root function is not registered"))?;
    let mut body = Vec::with_capacity(coefficients.len());
    for c in &coefficients {
        body.push(builder.rational(c)?);
    }
    let slot = ctx.slot(0)?;
    let lambda = ctx.lambda(1, builder.polynomial_at(&body, slot)?)?;
    let value = ctx.construct(function, &[lambda, builder.integer(index as i64)?])?;
    let (_, primitive) = RationalPolynomial::new(coefficients)
        .content_and_primitive_part(ctx.run())
        .map_err(crate::polynomial_error)?;
    let real = primitive
        .real_root_count(None, None, ctx.run())
        .map_err(crate::polynomial_error)?
        .ok_or_else(|| crate::internal("an unbounded root count has endpoints"))?;
    Ok((value, index < real))
}

pub(super) struct Writer<'b, 'c, 'w> {
    pub(super) builder: &'b Builder<'c, 'w>,
    pub(super) monomials: Vec<Expr>,
}

impl<'b, 'c, 'w> Writer<'b, 'c, 'w> {
    /// For functions of the variable and of the square root of a polynomial.
    pub(super) fn with_square_root(
        builder: &'b Builder<'c, 'w>,
        radicand: &Polynomial<Rational>,
    ) -> Result<Self, Error> {
        let mut writer = Writer {
            builder,
            monomials: vec![builder.integer(1)?],
        };
        let radicand = writer.polynomial(radicand, &|c: &Rational| builder.rational(c))?;
        writer.monomials.push(builder.square_root(radicand)?);
        Ok(writer)
    }
}

impl Writer<'_, '_, '_> {
    /// The logarithms and arctangents over the real field.
    fn real_form<K: Constants>(
        &self,
        k: &K,
        form: &RealLogarithms<K>,
        terms: &mut Vec<Expr>,
    ) -> Result<(), Error> {
        let builder = self.builder;
        // Any real root will do, and the field has one. Its modulus has no
        // letters.
        let (generator, _) = generator(builder, k, &form.reals)?
            .ok_or_else(|| crate::internal("a real field has letters in its modulus"))?;
        let constant = |c: &Polynomial<K::Element>| {
            let mut coefficients = Vec::with_capacity(c.coefficients().len());
            for entry in c.coefficients() {
                coefficients.push(k.expression(builder, entry)?);
            }
            builder.polynomial_at(&coefficients, generator)
        };
        let scale = builder.square_root(constant(&form.radicand)?)?;
        for (coefficient, argument) in &form.logarithms {
            let argument = primitive(k, &form.reals, argument)?;
            let argument = self.element(&argument, &constant)?;
            terms.push(
                builder.multiply(&[constant(coefficient)?, builder.logarithm(argument, true)?])?,
            );
        }
        for term in &form.arctangents {
            let ratio = builder.divide(
                self.element(&term.numerator, &constant)?,
                self.element(&term.denominator, &constant)?,
            )?;
            let argument = builder.multiply(&[scale, ratio])?;
            terms.push(builder.multiply(&[
                constant(&term.coefficient)?,
                scale,
                builder.function("arctan", argument)?,
            ])?);
        }
        Ok(())
    }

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

    pub(super) fn fraction<E: Clone + PartialEq + std::fmt::Debug>(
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

    pub(super) fn polynomial<E: Clone + PartialEq + std::fmt::Debug>(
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
