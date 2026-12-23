//! Move strict scalar arithmetic inside a single ordered partition, or
//! zip two piecewise operands with identical tests in identical order.
//! Never form a product of partitions.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, FunctionId, NodeView};

use super::Tools;
use crate::rewrite::{Rewrite, arguments_of};

pub(super) fn applies(tools: &Tools<'_, '_>, _: FunctionId, args: &[Expr]) -> Result<bool, Error> {
    let [a, b] = args else { return Ok(false) };
    Ok(branches(tools.ctx, *a)?.is_some() || branches(tools.ctx, *b)?.is_some())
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
    let (a, b) = match (branches(ctx, *a)?, branches(ctx, *b)?) {
        (Some(partition), None) => return lift(tools, input, function, partition, *b),
        (None, Some(partition)) => return lift(tools, input, function, partition, *a),
        (Some(a), Some(b)) => (a, b),
        (None, None) => return Ok(None),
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

fn lift(
    tools: &mut Tools<'_, '_>,
    input: Expr,
    function: FunctionId,
    branches: &[Expr],
    scalar: Expr,
) -> Result<Option<Rewrite>, Error> {
    let Some(proposal) = lift_scalar(tools.ctx, function, branches, scalar)? else {
        return Ok(None);
    };
    let candidate = tools.best(input, vec![proposal])?;
    if let Some(rewrite) = candidate
        && verin_checking::exact_simplification(tools.ctx, input, rewrite.output)?
    {
        return Ok(Some(rewrite));
    }
    Ok(None)
}

/// Move a strict scalar operation into a single ordered partition. The
/// scalar is not used to decide any test, and a pole in the scalar leaves
/// the result undefined in every branch rather than changing a test.
fn lift_scalar(
    ctx: &Ctx<'_>,
    function: FunctionId,
    branches: &[Expr],
    scalar: Expr,
) -> Result<Option<Rewrite>, Error> {
    if branches.len() > 16 || !ctx.facts(scalar)?.is_finite_scalar() {
        return Ok(None);
    }
    let mut lifted = Vec::with_capacity(branches.len());
    for &[value, condition] in branches.as_chunks::<2>().0 {
        ctx.check()?;
        if !ctx.facts(value)?.is_finite_scalar() {
            return Ok(None);
        }
        let next = match ctx.construct(function, &[value, scalar]) {
            Ok(next) => next,
            Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => {
                return Ok(None);
            }
            Err(error) => return Err(error),
        };
        lifted.extend([next, condition]);
    }
    match ctx.construct_builtin(B::Piecewise, &lifted) {
        Ok(next) => Ok(Some(Rewrite::new(next, &[]))),
        Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => Ok(None),
        Err(error) => Err(error),
    }
}
