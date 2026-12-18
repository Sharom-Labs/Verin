//! The power rule on one term `c xⁿ`, `c` and `n` free of `x`:
//! `c x^(n+1)/(n+1)`, and `c log(x)` (`c log(|x|)` for a real `x`) at
//! `n = −1`. A symbolic `n` gives the complete case split
//! `Piecewise((c x^(n+1)/(n+1), n ≠ −1), otherwise=c log(x))`.

use verin_kernel::{BuiltinFunction, Error, Expr, NodeView};

use crate::dependence::Dependence;
use crate::operation::Integrator;

pub(crate) fn integrate(
    integrator: &Integrator<'_, '_>,
    dependence: &mut Dependence,
    term: Expr,
) -> Result<Option<Expr>, Error> {
    let ctx = integrator.ctx;
    let x = integrator.variable;
    let factors: Vec<Expr> = match ctx.view(term)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Multiply.id() => arguments.to_vec(),
        _ => vec![term],
    };
    let mut coefficient = Vec::new();
    let mut power = None;
    for factor in factors {
        if !dependence.mentions(ctx, factor)? {
            coefficient.push(factor);
        } else if power.is_some() {
            return Ok(None);
        } else {
            power = Some(factor);
        }
    }
    let Some(power) = power else {
        return Ok(None);
    };
    let builder = integrator.builder(Vec::new())?;
    let exponent = if power == x {
        builder.integer(1)?
    } else {
        match ctx.view(power)? {
            NodeView::Call {
                function,
                arguments: &[base, exponent],
            } if function == BuiltinFunction::Power.id()
                && base == x
                && !dependence.mentions(ctx, exponent)? =>
            {
                exponent
            }
            _ => return Ok(None),
        }
    };
    let c = builder.multiply(&coefficient)?;
    let minus_one = builder.integer(-1)?;
    let logarithm = || -> Result<Expr, Error> {
        let real = integrator.is_real(x)?;
        let reading = verin_rewriting::unit_hooks::coherent_reading(ctx, x)?;
        let value = builder.multiply(&[c, builder.logarithm(reading, real)?])?;
        integrator.with_derivative_guards(value)
    };
    if exponent == minus_one {
        return logarithm().map(Some);
    }
    let raised = builder.add(&[exponent, builder.integer(1)?])?;
    let general = builder.multiply(&[c, ctx.power(x, raised)?])?;
    let general = builder.divide(general, raised)?;
    if matches!(
        ctx.view(exponent)?,
        NodeView::Integer(_) | NodeView::Rational(_)
    ) {
        return integrator.with_derivative_guards(general).map(Some);
    }
    let condition = ctx.construct_builtin(BuiltinFunction::NotEqual, &[exponent, minus_one])?;
    let general = integrator.with_derivative_guards(general)?;
    let otherwise = ctx.construct_builtin(BuiltinFunction::True, &[])?;
    ctx.construct_builtin(
        BuiltinFunction::Piecewise,
        &[general, condition, logarithm()?, otherwise],
    )
    .map(Some)
}
