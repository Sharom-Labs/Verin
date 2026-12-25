//! The registered operations and the guard handling they share.

mod algebraic_gcd;
pub(crate) mod apart;
pub(crate) mod cancel;
mod cancel_radicals;
pub(crate) mod degree;
pub(crate) mod expand;
pub(crate) mod factor;
pub(crate) mod gaussian_gcd;
pub(crate) mod gcd;
pub(crate) mod groebner;
pub(crate) mod resultant;
pub(crate) mod together;

use verin_kernel::{Ctx, Error, Expr, NodeView, Value};

use crate::error::invalid_arguments;

/// The value under `e`'s guards, and the guards.
pub(crate) fn split_guards(ctx: &Ctx<'_>, e: Expr) -> Result<(Expr, Vec<Expr>), Error> {
    Ok(match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
        _ => (e, Vec::new()),
    })
}

/// `value` carrying `conditions` (kept guards first, then new ones).
pub(crate) fn with_guards(ctx: &Ctx<'_>, value: Expr, conditions: &[Expr]) -> Result<Expr, Error> {
    if conditions.is_empty() {
        return Ok(value);
    }
    ctx.guarded(value, conditions)
}

/// The single expression argument of a one-argument operation.
pub(crate) fn one_expression(operation: &str, arguments: &[Value]) -> Result<Expr, Error> {
    match arguments {
        [Value::Expr(e)] => Ok(*e),
        _ => Err(invalid_arguments(operation, "one expression")),
    }
}

/// Runs `body` on the value of a one-argument operation's expression and
/// puts the input's guards back on the result.
///
/// While recording, the step carries a certificate of `kind` with payload
/// `[input, result]` (`expansion` and `factorization`).
pub(crate) fn guarded_operation(
    ctx: &Ctx<'_>,
    operation: &str,
    kind: &str,
    arguments: &[Value],
    body: impl FnOnce(Expr, &[Expr]) -> Result<(Expr, Vec<Expr>), Error>,
) -> Result<Value, Error> {
    let e = ctx.force(one_expression(operation, arguments)?)?;
    let (value, mut guards) = split_guards(ctx, e)?;
    let (result, added) = body(value, &guards)?;
    guards.extend(added);
    let output = with_guards(ctx, result, &guards)?;
    if ctx.recording() {
        crate::certificates::record(ctx, operation, &[e], output, kind, vec![e, output])?;
    }
    Ok(Value::Expr(output))
}
