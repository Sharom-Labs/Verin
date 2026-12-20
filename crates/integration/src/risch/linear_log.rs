//! The degree-one primitive-monomial reduction with a polynomial
//! coefficient, also valid for a real absolute logarithm on each cell.
use super::*;
use crate::build::{Expressible, logarithms::absolute_argument};

pub(super) fn integrate(
    i: &Integrator<'_, '_>,
    b: &Builder<'_, '_>,
    e: Expr,
) -> Result<Option<Expr>, Error> {
    let ctx = b.ctx;
    let mut factors = args(ctx, e, B::Multiply)?;
    let mut dep = Dependence::new(b.variable);
    let mut mode = None;
    for (j, &term) in factors.iter().enumerate() {
        if let NodeView::Call {
            function,
            arguments: &[u],
        } = ctx.view(term)?
            && function == B::Log.id()
            && dep.mentions(ctx, u)?
        {
            if mode.is_some() {
                return Ok(None);
            }
            mode = Some((j, term, u));
        }
    }
    let Some((j, log, argument)) = mode else {
        return Ok(None);
    };
    let (u, took_absolute) = match reading::parameters(ctx, &mut dep, argument)? {
        Some(_) => (argument, false),
        None => {
            if !b.real {
                return Ok(None);
            }
            let Some(u) = absolute_argument(b, argument)? else {
                return Ok(None);
            };
            let Some(parameters) = reading::parameters(ctx, &mut dep, u)? else {
                return Ok(None);
            };
            if !i.builder(parameters)?.real {
                return Ok(None);
            }
            (u, true)
        }
    };
    factors.remove(j);
    let f = b.multiply(&factors)?;
    let Some(parameters) = reading::parameters(ctx, &mut dep, f)? else {
        return Ok(None);
    };
    let k = &K::new(ctx, parameters.len());
    let fraction = reading::read(k, &dep, &parameters, f)?;
    // A polynomial primitive requires no coefficient pivot. Preserve
    // the original denominator if it is a parameter-only expression.
    if fraction.denominator.degree() != Some(0) {
        return Ok(None);
    }
    let base = i.builder(parameters)?;
    let d = fraction.denominator.coefficient(k, 0);
    // The polynomial coefficient is read before cancellation. A pole
    // in a parameter must not disappear merely because the constructed
    // coefficients can be reduced in the rational field.
    let denominator_guard = if k.as_rational(&d).is_none() {
        Some(ctx.construct_builtin(B::NotEqual, &[k.expression(&base, &d)?, b.integer(0)?])?)
    } else {
        None
    };
    let mut primitive = vec![b.integer(0)?];
    for (degree, c) in fraction.numerator.coefficients().iter().enumerate() {
        let scale = k.multiply(&d, &k.integer(degree as i64 + 1)?)?;
        primitive.push(k.expression(&base, &k.divide(c, &scale)?)?);
    }
    let primitive = b.polynomial_at(&primitive, b.variable)?;
    // D log|u| = Du/u on every open real interval where u != 0.
    // Keep the original logarithm in the answer; replacing it by log(u)
    // would select the wrong primitive on negative arguments.
    let Some(du) = derivative(b, u)? else {
        return Ok(None);
    };
    let remainder = b.divide(b.multiply(&[primitive, du])?, u)?;
    let (remainder, guards) = match ctx.view(remainder)? {
        NodeView::Guarded { value, conditions } => (value, conditions),
        _ => (remainder, &[][..]),
    };
    let Some(parameters) = reading::parameters(ctx, &mut dep, remainder)? else {
        return Ok(None);
    };
    let Some(correction) = i.rational(remainder, &dep, parameters, 1, false)? else {
        return Ok(None);
    };
    if !verin_rewriting::is_complete(ctx, correction)? {
        return Ok(None);
    }
    let value = b.add(&[
        b.multiply(&[primitive, log])?,
        b.multiply(&[b.integer(-1)?, correction])?,
    ])?;
    let value = if took_absolute {
        let nonzero = ctx.construct_builtin(B::NotEqual, &[u, b.integer(0)?])?;
        ctx.guarded(value, &[nonzero])?
    } else {
        value
    };
    let value = ctx.guarded(value, denominator_guard.as_slice())?;
    ctx.guarded(value, guards).map(Some)
}
