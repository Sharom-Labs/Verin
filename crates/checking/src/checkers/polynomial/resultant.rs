//! The `resultant` and `discriminant` checkers and certificates: the
//! Sylvester determinant, exactly for small Gaussian coefficient arrays
//! (`CedarProved`), otherwise at sample points (`NumericallyChecked`).
//!
//! `res(a, b)` is the determinant of the Sylvester matrix of `a` (degree
//! `m`) and `b` (degree `n`), `a`'s rows first, and zero when either is
//! zero. `disc(f)` for degree `m >= 1` satisfies
//! `lc(f) disc(f) = (-1)^(m (m - 1) / 2) res(f, f')`, with `f'` of formal
//! degree `m - 1`. Points where `lc(f)` vanishes are skipped.

use cedar_arithmetic::Integer;
use cedar_kernel::{BuiltinFunction, Ctx, Error, EvidenceLevel, Expr, Value};

use super::super::gaussian::Gaussian;
use super::arithmetic::Polynomial;
use super::split;
use super::sylvester::{constant_resultant, point_determinant};
use super::variable::{Expected, InVariable, decide};
use crate::core::sylvester::discriminant_value;

/// `resultant(a, b, variable) = result`.
pub(crate) fn check_resultant(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let ([Value::Expr(a), Value::Expr(b), Value::Expr(variable)], Value::Expr(result)) =
        (inputs, output)
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    resultant(ctx, *a, *b, *variable, *result, || {
        super::tuple_claim(ctx, inputs, output)
    })
}

/// `discriminant(f, variable) = result`.
pub(crate) fn check_discriminant(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let ([Value::Expr(f), Value::Expr(variable)], Value::Expr(result)) = (inputs, output) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    discriminant(ctx, *f, *variable, *result, || {
        super::tuple_claim(ctx, inputs, output)
    })
}

/// A `resultant` payload `[a, b, variable, result]` or a `discriminant`
/// payload `[f, variable, result]`.
pub(crate) fn check_resultant_payload(
    ctx: &Ctx<'_>,
    payload: &[Expr],
) -> Result<EvidenceLevel, Error> {
    let claim = || ctx.construct_builtin(BuiltinFunction::Tuple, payload);
    match *payload {
        [a, b, variable, result] => resultant(ctx, a, b, variable, result, claim),
        _ => Ok(EvidenceLevel::Failed),
    }
}

pub(crate) fn check_discriminant_payload(
    ctx: &Ctx<'_>,
    payload: &[Expr],
) -> Result<EvidenceLevel, Error> {
    let claim = || ctx.construct_builtin(BuiltinFunction::Tuple, payload);
    match *payload {
        [f, variable, result] => discriminant(ctx, f, variable, result, claim),
        _ => Ok(EvidenceLevel::Failed),
    }
}

fn resultant(
    ctx: &Ctx<'_>,
    a: Expr,
    b: Expr,
    variable: Expr,
    result: Expr,
    claim: impl FnOnce() -> Result<Expr, Error>,
) -> Result<EvidenceLevel, Error> {
    let (a_value, mut given) = split(ctx, a)?;
    let (b_value, b_guards) = split(ctx, b)?;
    given.extend(b_guards);
    let (result_value, _) = split(ctx, result)?;
    let Some(reading) = InVariable::new(ctx, &[a_value, b_value, result_value], variable)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let (Some(pa), Some(pb)) = (
        reading.polynomial(ctx, a_value)?,
        reading.polynomial(ctx, b_value)?,
    ) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    // The Sylvester matrix is built from both degrees (R1 in
    // docs/design/checker-extraction.md).
    if !reading.degree_shown(ctx, &pa)? || !reading.degree_shown(ctx, &pb)? {
        return Ok(EvidenceLevel::Unsupported);
    }
    let (f, g) = (reading.coefficients(&pa), reading.coefficients(&pb));
    let width = reading.width();
    let exact = constant_resultant(&f, &g, ctx)?.map(|value| Polynomial::constant(width, value));
    let claimed = Expected {
        reading: &reading,
        results: vec![result],
        given,
        roots: vec![a, b, result],
    };
    decide(
        ctx,
        &claimed,
        exact.map(|p| vec![p]),
        |values| {
            let (f, g) = (at(&f, values, ctx)?, at(&g, values, ctx)?);
            Ok(point_determinant(f, g, 0, Gaussian::ZERO, ctx)?.map(|d| vec![d]))
        },
        claim,
        "a resultant",
    )
}

fn discriminant(
    ctx: &Ctx<'_>,
    f: Expr,
    variable: Expr,
    result: Expr,
    claim: impl FnOnce() -> Result<Expr, Error>,
) -> Result<EvidenceLevel, Error> {
    let (f_value, given) = split(ctx, f)?;
    let (result_value, _) = split(ctx, result)?;
    let Some(reading) = InVariable::new(ctx, &[f_value, result_value], variable)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let Some(pf) = reading.polynomial(ctx, f_value)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    if !reading.degree_shown(ctx, &pf)? {
        return Ok(EvidenceLevel::Unsupported);
    }
    let coefficients = reading.coefficients(&pf);
    let Some(m) = coefficients.len().checked_sub(1).filter(|&m| m >= 1) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let width = reading.width();
    let mut derivative = Vec::with_capacity(m);
    for (power, coefficient) in coefficients.iter().enumerate().skip(1) {
        derivative.push(coefficient.scale(&count(power), ctx)?);
    }
    let lead = coefficients[m].clone();
    let exact = if let (Some(value), Some(leader)) = (
        constant_resultant(&coefficients, &derivative, ctx)?,
        lead.constant_value(),
    ) {
        discriminant_value(&value, &leader, m, ctx.run())?.map(|d| Polynomial::constant(width, d))
    } else {
        None
    };
    let claimed = Expected {
        reading: &reading,
        results: vec![result],
        given,
        roots: vec![f, result],
    };
    decide(
        ctx,
        &claimed,
        exact.map(|p| vec![p]),
        |values| {
            let run = ctx.run();
            let f = at(&coefficients, values, ctx)?;
            if f[m].is_zero() {
                return Ok(None);
            }
            let derivative = at(&derivative, values, ctx)?;
            let leader = f[m].clone();
            let Some(determinant) = point_determinant(f, derivative, 0, Gaussian::ZERO, ctx)?
            else {
                return Ok(None);
            };
            Ok(discriminant_value(&determinant, &leader, m, run)?.map(|value| vec![value]))
        },
        claim,
        "a discriminant",
    )
}

/// `n` as a Gaussian rational.
fn count(n: usize) -> Gaussian {
    Gaussian::real(cedar_arithmetic::Rational::from_integer(Integer::from_u64(
        n as u64,
    )))
}

/// Each coefficient's value at the point.
pub(crate) fn at(
    coefficients: &[Polynomial],
    values: &[Gaussian],
    ctx: &Ctx<'_>,
) -> Result<Vec<Gaussian>, Error> {
    coefficients
        .iter()
        .map(|c| c.evaluate(values, ctx))
        .collect()
}
