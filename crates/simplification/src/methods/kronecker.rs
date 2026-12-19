//! Exact contractions of the Kronecker equality indicator.

use verin_kernel::{BuiltinFunction as B, Error, Expr, NodeView};

use super::Tools;
use crate::rewrite::{Rewrite, arguments_of, integer};

pub(super) fn simplify(
    tools: &mut Tools<'_, '_>,
    e: Expr,
    _: bool,
) -> Result<Option<Rewrite>, Error> {
    let Some(delta) = tools.special.kronecker else {
        return Ok(None);
    };
    if let Some(&[a, b]) = arguments_of(tools.ctx, e, delta)? {
        diagonal(tools, e, a, b)
    } else {
        idempotence(tools, e)
    }
}

fn diagonal(
    tools: &mut Tools<'_, '_>,
    e: Expr,
    a: Expr,
    b: Expr,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    // The diagonal rule erases its arguments. A bare symbol is total;
    // evaluating a partial expression twice is not the same as dropping it.
    if a != b || !matches!(ctx.view(a)?, NodeView::Symbol(_)) || !ctx.facts(a)?.is_finite_scalar() {
        return Ok(None);
    }
    tools.best(
        e,
        vec![Rewrite::new(
            integer(ctx, 1)?,
            &["Verin.Rules.kroneckerDiagonal"],
        )],
    )
}

fn idempotence(tools: &mut Tools<'_, '_>, e: Expr) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let Some(&[base, exponent]) = arguments_of(ctx, e, B::Power.id())? else {
        return Ok(None);
    };
    if !matches!(ctx.view(exponent)?, NodeView::Integer(n) if n.signum() > 0)
        || !ctx.facts(base)?.is_finite_scalar()
    {
        return Ok(None);
    }
    tools.best(
        e,
        vec![Rewrite::new(base, &["Verin.Rules.kroneckerPositivePower"])],
    )
}
