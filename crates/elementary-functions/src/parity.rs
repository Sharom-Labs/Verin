//! Signs of arguments, for the parity rules: `f(-a) = ±f(a)` when the
//! argument is visibly negative.

use cedar_arithmetic::Integer;
use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView};

use crate::facts::number;

/// Whether `argument` is a negative number or a product with a negative
/// rational coefficient.
pub(crate) fn negative(ctx: &Ctx<'_>, argument: Expr) -> Result<bool, Error> {
    if let Some(value) = number(ctx, argument)? {
        return Ok(value.signum() < 0);
    }
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(argument)?
        && function == BuiltinFunction::Multiply.id()
    {
        for &factor in arguments {
            if let Some(value) = number(ctx, factor)? {
                return Ok(value.signum() < 0);
            }
        }
    }
    Ok(false)
}

/// `-e`.
pub(crate) fn negate(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.multiply(ctx.integer(Integer::from_i64(-1))?, e)
}
