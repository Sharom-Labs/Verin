//! Two radicals of linear functions as one radical of their ratio.
//!
//! For `u` and `v` real and linear in `x`, and `p + r` an integer,
//! `u^p v^r = R · (u/v)^p · v^(p+r)` with `R` constant on every interval
//! where `u v ≠ 0`: with principal powers, `log(u/v) = log u − log v + 2πi n`
//! for an integer `n` that changes only where `u` or `v` changes sign, so
//! `R = e^(−2πi n p)`. There `∫ f = R · ∫ f'`, where `f'` has the single
//! radical `(u/v)^p` of a linear fractional function, which the linear
//! fractional chart rationalizes. The answer carries the guards `u ≠ 0` and
//! `v ≠ 0`, as for Rubi's piecewise constant extraction (`power_factors`).
//! This reaches Rubi's base cases such as `∫ 1/(√(a + b x) √(c + d x))` and
//! `∫ 1/(√(1 − 2x) (2 + 3x) √(3 + 5x))`.

use verin_kernel::{BuiltinFunction as B, Error, Expr, Integer, NodeView, Rational};

use crate::{dependence::Dependence, field::ParameterField, operation::Integrator, reading};

use super::{Charts, Power, powers, solve};

pub(super) fn integrate(
    i: &Integrator<'_, '_>,
    e: Expr,
    radicals: &[Power],
    cases: u32,
) -> Result<Option<Expr>, Error> {
    let ctx = i.ctx;
    let NodeView::Call {
        function,
        arguments: factors,
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if function != B::Multiply.id() {
        return Ok(None);
    }
    // Exactly two radicals, both factors of the product.
    let [first, second] = radicals else {
        return Ok(None);
    };
    if first.base == second.base
        || !factors.contains(&first.expression)
        || !factors.contains(&second.expression)
        || (first.numerator * second.denominator + second.numerator * first.denominator)
            % (first.denominator * second.denominator)
            != 0
        || !linear(i, first.base)?
        || !linear(i, second.base)?
    {
        return Ok(None);
    }
    let (u, v) = (first.base, second.base);
    let exponent = |numerator: i64, denominator: i64| -> Result<Expr, Error> {
        ctx.rational(Rational::new(
            Integer::from_i64(numerator),
            Integer::from_i64(denominator),
            ctx.run(),
        )?)
    };
    let p = exponent(first.numerator, first.denominator)?;
    let sum = (first.numerator * second.denominator + second.numerator * first.denominator)
        / (first.denominator * second.denominator);
    let ratio = ctx.multiply(u, ctx.power(v, ctx.integer(Integer::from_i64(-1))?)?)?;
    let merged = ctx.multiply(
        ctx.power(ratio, p)?,
        ctx.power(v, ctx.integer(Integer::from_i64(sum))?)?,
    )?;
    let mut rest: Vec<Expr> = factors
        .iter()
        .copied()
        .filter(|&f| f != first.expression && f != second.expression)
        .collect();
    rest.push(merged);
    let integrand = ctx.construct_builtin(B::Multiply, &rest)?;
    let radicals = powers(ctx, i.variable, integrand)?;
    if radicals.len() != 1 || radicals[0].base != ratio {
        return Ok(None);
    }
    let Some(value) = solve(i, integrand, 0, &radicals, false, cases, Charts::Every)? else {
        return Ok(None);
    };
    // The locally constant `u^p v^r / ((u/v)^p v^(p+r))`.
    let constant = ctx.multiply(
        ctx.multiply(first.expression, second.expression)?,
        ctx.power(merged, ctx.integer(Integer::from_i64(-1))?)?,
    )?;
    let zero = ctx.integer(Integer::ZERO)?;
    let guards = [
        ctx.construct_builtin(B::NotEqual, &[u, zero])?,
        ctx.construct_builtin(B::NotEqual, &[v, zero])?,
    ];
    ctx.guarded(ctx.multiply(constant, value)?, &guards)
        .map(Some)
}

/// Whether `e` is a real polynomial of degree one in the variable.
fn linear(i: &Integrator<'_, '_>, e: Expr) -> Result<bool, Error> {
    let ctx = i.ctx;
    let mut dependence = Dependence::new(i.variable);
    let Some(parameters) = reading::parameters(ctx, &mut dependence, e)? else {
        return Ok(false);
    };
    if !i.builder(parameters.clone())?.real {
        return Ok(false);
    }
    let field = ParameterField::new(ctx, parameters.len());
    let f = reading::read(&field, &dependence, &parameters, e)?;
    Ok(f.numerator.degree() == Some(1) && f.denominator.degree() == Some(0))
}
