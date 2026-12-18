//! Keep the haversine family folded unless unfolding and one matching
//! pass produce a cheaper equivalent expression.

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, FunctionId, NodeView, PropertyKey, PropertyValue, Value,
};

use super::{Tools, trig};
use crate::rewrite::Rewrite;

fn definition(
    ctx: &Ctx<'_>,
    key: PropertyKey,
    f: FunctionId,
) -> Option<verin_kernel::Implementation> {
    match ctx.property(f, key)? {
        PropertyValue::Native(define) => Some(*define),
        _ => None,
    }
}

fn arithmetic(f: FunctionId) -> bool {
    [B::Add, B::Multiply, B::Power].iter().any(|b| f == b.id())
}

pub(super) fn applies(tools: &Tools<'_, '_>, f: FunctionId, args: &[Expr]) -> Result<bool, Error> {
    fn contains(
        ctx: &Ctx<'_>,
        key: PropertyKey,
        f: FunctionId,
        args: &[Expr],
        left: &mut usize,
    ) -> Result<bool, Error> {
        if *left == 0 {
            return Ok(false);
        }
        *left -= 1;
        if definition(ctx, key, f).is_some() {
            return Ok(true);
        }
        if arithmetic(f) {
            for &arg in args {
                if *left == 0 {
                    break;
                }
                if let NodeView::Call {
                    function,
                    arguments,
                } = ctx.view(arg)?
                    && contains(ctx, key, function, arguments, left)?
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }
    match tools.measure.elementary_definition {
        Some(key) => contains(tools.ctx, key, f, args, &mut 64),
        None => Ok(false),
    }
}

fn unfold(ctx: &Ctx<'_>, key: PropertyKey, node: Expr, left: &mut usize) -> Result<Expr, Error> {
    if *left == 0 {
        return Ok(node);
    }
    *left -= 1;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(node)?
    else {
        return Ok(node);
    };
    if let Some(define) = definition(ctx, key, function) {
        let args = arguments
            .iter()
            .copied()
            .map(Value::Expr)
            .collect::<Vec<_>>();
        return match define(ctx, &args)? {
            Value::Expr(value) => unfold(ctx, key, value, left),
            _ => Ok(node),
        };
    }
    if !arithmetic(function) {
        return Ok(node);
    }
    let args = arguments
        .iter()
        .map(|&argument| unfold(ctx, key, argument, left))
        .collect::<Result<Vec<_>, _>>()?;
    if args == arguments {
        Ok(node)
    } else {
        ctx.construct(function, &args)
    }
}

pub(super) fn simplify(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    _: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let Some(key) = tools.measure.elementary_definition else {
        return Ok(None);
    };
    let unfolded = match unfold(ctx, key, node, &mut 64) {
        Err(error) if matches!(error.kind, verin_kernel::ErrorKind::Undefined { .. }) => {
            return Ok(None);
        }
        other => other?,
    };
    if unfolded == node {
        return Ok(None);
    }
    let mut candidates = vec![Rewrite::new(unfolded, &[])];
    if let Some(matched) = trig::matching(tools, unfolded, true)? {
        candidates.push(Rewrite::new(matched.output, &[]));
    }
    tools.best(node, candidates)
}
