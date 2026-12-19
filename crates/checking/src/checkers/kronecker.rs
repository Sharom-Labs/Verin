//! Match the exact Kronecker schemas independently of the rewrite rules.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView};

pub(super) fn diagonal(ctx: &Ctx<'_>, input: Expr) -> Result<bool, Error> {
    Ok(
        matches!(ctx.view(input)?, NodeView::Call { function, arguments: [a, b] }
        if Some(function) == ctx.registry().function("kronecker_delta") && a == b
            && matches!(ctx.view(*a)?, NodeView::Symbol(_)) && ctx.facts(*a)?.is_finite_scalar()),
    )
}

pub(super) fn idempotent(ctx: &Ctx<'_>, input: Expr, output: Expr) -> Result<bool, Error> {
    Ok(
        matches!(ctx.view(input)?, NodeView::Call { function, arguments: [base, exponent] }
        if function == B::Power.id() && *base == output && ctx.facts(output)?.is_finite_scalar()
            && matches!(ctx.view(*exponent)?, NodeView::Integer(n) if n.signum() > 0)),
    )
}
