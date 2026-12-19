//! Zip two normally strict scalar operations on piecewise operands with
//! identical tests in identical order. Never form a product of partitions.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, FunctionId, NodeView};

use super::Tools;
use crate::rewrite::{Rewrite, arguments_of};

pub(super) fn applies(tools: &Tools<'_, '_>, _: FunctionId, args: &[Expr]) -> Result<bool, Error> {
    let [a, b] = args else { return Ok(false) };
    Ok(branches(tools.ctx, *a)?.is_some() && branches(tools.ctx, *b)?.is_some())
}

fn branches<'w>(ctx: &Ctx<'w>, e: Expr) -> Result<Option<&'w [Expr]>, Error> {
    arguments_of(ctx, e, B::Piecewise.id())
}

pub(super) fn simplify(
    tools: &mut Tools<'_, '_>,
    input: Expr,
    _root: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let NodeView::Call {
        function,
        arguments: [a, b],
    } = ctx.view(input)?
    else {
        return Ok(None);
    };
    let (Some(a), Some(b)) = (branches(ctx, *a)?, branches(ctx, *b)?) else {
        return Ok(None);
    };
    if a.len() != b.len() {
        return Ok(None);
    }
    let pairs = || a.as_chunks::<2>().0.iter().zip(b.as_chunks::<2>().0);
    for (i, (left, right)) in pairs().enumerate() {
        super::checkpoint(ctx, i)?;
        if left[1] != right[1]
            || !ctx.facts(left[0])?.is_finite_scalar()
            || !ctx.facts(right[0])?.is_finite_scalar()
        {
            return Ok(None);
        }
    }
    let mut zipped = Vec::with_capacity(a.len());
    for (i, (left, right)) in pairs().enumerate() {
        super::checkpoint(ctx, i)?;
        zipped.push(ctx.construct(function, &[left[0], right[0]])?);
        zipped.push(left[1]);
    }
    let output = ctx.construct_builtin(B::Piecewise, &zipped)?;
    tools.best(
        input,
        vec![Rewrite::new(output, &["Verin.Rules.piecewiseZipStrict"])],
    )
}
