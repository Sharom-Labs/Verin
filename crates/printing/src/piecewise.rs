//! What the printers share for piecewise values.

use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView};

/// Whether `condition` is the constant `true`: the otherwise branch's.
pub(crate) fn is_otherwise(ctx: &Ctx<'_>, condition: Expr) -> Result<bool, Error> {
    Ok(matches!(
        ctx.view(condition)?,
        NodeView::Call { function, arguments }
            if function == BuiltinFunction::True.id() && arguments.is_empty()
    ))
}
