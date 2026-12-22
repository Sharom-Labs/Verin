//! Limits of special functions along a real tail, after resolving the
//! tendency and real domain of the argument.

use verin_kernel::{Expr, Integer, NodeView};

use super::{Answer, Outcome, Stop, attempt, gruntz::Gruntz, soften};
use crate::derivative::{
    complete_gamma,
    named::{Named, NamedFunctions},
};

pub(super) fn at_top(method: &mut Gruntz<'_, '_>, e: Expr) -> Result<Option<Answer>, Stop> {
    let ctx = method.ctx;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    let Some(
        head @ (Named::GammaFunction | Named::LogGamma | Named::GammaLower | Named::GammaUpper),
    ) = NamedFunctions::default().of(ctx, function)
    else {
        return Ok(None);
    };
    let x = arguments[0];
    let shape = arguments.get(1).copied();
    if let Some(shape) = shape
        && (method.mentions(shape)? || !ctx.facts(shape)?.is_finite_scalar())
    {
        return Ok(None);
    }
    if !super::outcome::is_real(ctx, x)?
        || !matches!(soften(method.limit(x))?, Some(Outcome::PositiveInfinity))
    {
        return Ok(None);
    }
    let mut conditions = Vec::new();
    let (outcome, theorem) = match head {
        Named::GammaFunction => (Outcome::PositiveInfinity, "Verin.Rules.gammaFunctionAtTop"),
        Named::LogGamma => (Outcome::PositiveInfinity, "Verin.Rules.logGammaAtTop"),
        Named::GammaUpper => (
            Outcome::Value(ctx.integer(Integer::ZERO)?),
            "Verin.Rules.gammaUpperAtTop",
        ),
        Named::GammaLower => {
            let Some(shape) = shape else { return Ok(None) };
            let Some(value) = attempt(Named::GammaFunction.call(ctx, &[shape]))? else {
                return Ok(None);
            };
            complete_gamma::conditions(ctx, Named::GammaFunction, &[shape], &mut conditions)?;
            (Outcome::Value(value), "Verin.Rules.gammaLowerAtTop")
        }
        _ => unreachable!(),
    };
    let mut cites = method.cites.clone();
    cites.push(theorem);
    Ok(Some(Answer {
        outcome,
        conditions,
        cites,
    }))
}
