//! Whether the variable can approach the point inside its declared set.
//!
//! The expression was simplified with the sign of the variable: for a positive
//! `x`, `abs(x)` is already `x`. Away from the declared set that is another
//! function, so its limit there is not computed.

use verin_kernel::{
    BuiltinFunction, Ctx, Error, Expr, FactBits, Integer, StandardDomain, Truth, Value,
};

use super::Problem;
use crate::series::point::{Point, Side};

pub(super) enum Approach {
    Possible,
    /// Possible where the condition on the point holds.
    Under(Expr),
    Impossible,
}

/// Approach to `problem.point` from `problem.side` through values with the
/// sign that the facts of the variable state. From both sides the point may be
/// zero, where the set ends.
pub(super) fn approach(ctx: &Ctx<'_>, problem: Problem) -> Result<Approach, Error> {
    let bits = ctx.facts(problem.variable)?.bits;
    let positive = if bits.contains(FactBits::POSITIVE | FactBits::NONNEGATIVE) {
        true
    } else if bits.contains(FactBits::NEGATIVE | FactBits::NONPOSITIVE) {
        false
    } else {
        return Ok(Approach::Possible);
    };
    let to = match problem.point {
        Point::Finite(to) => to,
        Point::PositiveInfinity if positive => return Ok(Approach::Possible),
        Point::NegativeInfinity if !positive => return Ok(Approach::Possible),
        _ => return Ok(Approach::Impossible),
    };
    let is_strict = match problem.side {
        Side::Left => positive,
        Side::Right => !positive,
        Side::Both => false,
    };
    let condition = if ctx
        .facts(to)?
        .domain
        .standard
        .contains(StandardDomain::REALS)
    {
        let relation = match (positive, is_strict) {
            (true, true) => BuiltinFunction::Greater,
            (true, false) => BuiltinFunction::GreaterOrEqual,
            (false, true) => BuiltinFunction::Less,
            (false, false) => BuiltinFunction::LessOrEqual,
        };
        ctx.construct_builtin(relation, &[to, ctx.integer(Integer::ZERO)?])?
    } else {
        // An order would claim that the point is real.
        let set = match (positive, is_strict) {
            (true, true) => "PositiveReals",
            (true, false) => "NonnegativeReals",
            (false, true) => "NegativeReals",
            (false, false) => "NonpositiveReals",
        };
        let Some(set) = ctx.registry().function(set) else {
            return Ok(Approach::Impossible);
        };
        let set = ctx.construct(set, &[])?;
        ctx.construct_builtin(BuiltinFunction::Element, &[to, set])?
    };
    let known = verin_rewriting::decide_condition(ctx, condition)?;
    // Where the point is undefined, so is the condition, which then stays.
    if known.proved()
        || (!known.refuted()
            && is_always(ctx, condition)?
            && verin_rewriting::condition_is_total(ctx, condition)?)
    {
        return Ok(Approach::Possible);
    }
    let fails = ctx.construct_builtin(BuiltinFunction::Not, &[condition])?;
    Ok(if known.refuted() || is_always(ctx, fails)? {
        Approach::Impossible
    } else {
        Approach::Under(condition)
    })
}

/// Whether the condition is proved for all values of its symbols.
fn is_always(ctx: &Ctx<'_>, condition: Expr) -> Result<bool, Error> {
    Ok(match ctx.operation("always") {
        Some(always) => ctx.call(always, &[Value::Expr(condition)])? == Value::Truth(Truth::True),
        None => false,
    })
}
