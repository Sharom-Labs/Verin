//! `cancel`: a rational function in lowest terms, `c * p / q` with `p` and
//! `q` expanded, coprime, primitive integer polynomials and `q` with a
//! positive leading coefficient.
//!
//! Definedness is never dropped: every factor divided out of the
//! denominator, and every denominator that moved into a numerator, becomes
//! a guard unless the result's denominator still excludes its zeros.
//! `cancel((x**2 - 1)/(x - 1))` is `x + 1  (x ≠ 1)`.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, Integer, Rational, Value};

use super::{one_expression, split_guards, with_guards};
use crate::convert::{Fraction, Generators, Mode, product, to_expression, to_fraction};
use crate::guards::removed_definedness;
use crate::ring::{
    IntegerPolynomial, bezout, divide_exact, gcd, only_variable, primitive_form, to_rational,
};

pub(crate) fn cancel_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let input = one_expression("cancel", arguments)?;
    let (e, mut guards) = split_guards(ctx, input)?;
    let generators = Generators::of(ctx, &[e], Mode::Fraction)?;
    let fraction = to_fraction(ctx, &generators, e)?;
    let reduced = reduce(ctx, &fraction)?;
    let mut removed = reduced.nonzero.clone();
    removed.push(reduced.common.clone());
    guards.extend(removed_definedness(
        ctx,
        &generators,
        &removed,
        &reduced.denominator,
    )?);
    let value = quotient_expression(
        ctx,
        &generators,
        &reduced.scale,
        &reduced.numerator,
        &reduced.denominator,
    )?;
    let output = with_guards(ctx, value, &guards)?;
    if ctx.recording() && !fraction.numerator.is_zero() {
        let payload = cofactors_payload(ctx, &generators, &fraction)?;
        // The payload proves the gcd of the numerator and denominator, so
        // that is the claim (a certificate claim must be bound to its
        // payload: B9 in docs/design/checker-extraction.md).
        let claim = ctx.construct_builtin(BuiltinFunction::Tuple, &payload[..3])?;
        crate::certificates::record_step(
            ctx,
            "cancel",
            vec![Value::Expr(input)],
            Value::Expr(output),
            claim,
            "gcd_cofactors",
            payload,
        )?;
    }
    Ok(Value::Expr(output))
}

/// `[p, q, g, p / g, q / g]` for the primitive numerator `p` and
/// denominator `q`, with Bézout coefficients `[s, t]` in one variable.
fn cofactors_payload(
    ctx: &Ctx<'_>,
    generators: &Generators,
    fraction: &Fraction,
) -> Result<Vec<Expr>, Error> {
    let (_, numerator) = primitive_form(ctx, &fraction.numerator)?;
    let (_, denominator) = primitive_form(ctx, &fraction.denominator)?;
    let common = gcd(ctx, &numerator, &denominator)?;
    let polynomials = [
        numerator.clone(),
        denominator.clone(),
        common.clone(),
        divide_exact(ctx, &numerator, &common)?,
        divide_exact(ctx, &denominator, &common)?,
    ];
    let mut payload = Vec::with_capacity(7);
    let mut rational = Vec::with_capacity(5);
    for polynomial in &polynomials {
        let value = to_rational(ctx, polynomial)?;
        payload.push(to_expression(ctx, generators, &value)?);
        rational.push(value);
    }
    if let Some(index) = only_variable(&[&numerator, &denominator]) {
        let (s, t) = bezout(ctx, &rational[0], &rational[1], &rational[2], index)?;
        payload.push(to_expression(ctx, generators, &s)?);
        payload.push(to_expression(ctx, generators, &t)?);
    }
    Ok(payload)
}

/// A fraction in lowest terms: `scale * numerator / denominator`.
pub(crate) struct Reduced {
    pub scale: Rational,
    pub numerator: IntegerPolynomial,
    pub denominator: IntegerPolynomial,
    /// The common factor divided out.
    pub common: IntegerPolynomial,
    /// The fraction's other polynomials that must stay nonzero.
    pub nonzero: Vec<IntegerPolynomial>,
}

pub(crate) fn reduce(ctx: &Ctx<'_>, fraction: &Fraction) -> Result<Reduced, Error> {
    let run = ctx.run();
    let (numerator_content, numerator) = primitive_form(ctx, &fraction.numerator)?;
    let (denominator_content, denominator) = primitive_form(ctx, &fraction.denominator)?;
    let mut nonzero = Vec::with_capacity(fraction.nonzero.len());
    for polynomial in &fraction.nonzero {
        nonzero.push(primitive_form(ctx, polynomial)?.1);
    }
    let common = gcd(ctx, &numerator, &denominator)?;
    let (mut numerator, mut denominator) = if numerator.is_zero() {
        // 0 / q is 0 wherever q ≠ 0: all of q is divided out.
        (
            numerator,
            crate::ring::integer_constant(denominator.variable_count(), Integer::ONE),
        )
    } else {
        (
            divide_exact(ctx, &numerator, &common)?,
            divide_exact(ctx, &denominator, &common)?,
        )
    };
    let common = if fraction.numerator.is_zero() {
        primitive_form(ctx, &fraction.denominator)?.1
    } else {
        common
    };
    if denominator
        .leading_term()
        .is_some_and(|(_, c)| c.is_negative())
    {
        numerator = numerator.negate();
        denominator = denominator.negate();
    }
    let scale = numerator_content
        .divide(&denominator_content, run)
        .map_err(Error::from)?;
    Ok(Reduced {
        scale,
        numerator,
        denominator,
        common,
        nonzero,
    })
}

/// `scale * numerator / denominator` as an expression.
pub(crate) fn quotient_expression(
    ctx: &Ctx<'_>,
    generators: &Generators,
    scale: &Rational,
    numerator: &IntegerPolynomial,
    denominator: &IntegerPolynomial,
) -> Result<Expr, Error> {
    let mut factors = Vec::with_capacity(3);
    if numerator.is_zero() {
        return ctx.integer(Integer::ZERO);
    }
    if *scale != Rational::ONE {
        factors.push(ctx.rational(scale.clone())?);
    }
    factors.push(to_expression(
        ctx,
        generators,
        &to_rational(ctx, numerator)?,
    )?);
    if !crate::ring::is_constant(denominator)
        || denominator
            .terms()
            .first()
            .is_some_and(|t| t.1 != Integer::ONE)
    {
        let bottom = to_expression(ctx, generators, &to_rational(ctx, denominator)?)?;
        factors.push(ctx.power(bottom, ctx.integer(Integer::from_i64(-1))?)?);
    }
    product(ctx, &factors)
}
