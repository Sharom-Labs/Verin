//! Keep the haversine family folded unless unfolding and one matching
//! pass produce a cheaper equivalent expression.

use cedar_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, FunctionId, NodeView, PropertyValue, Value,
};

use super::{Tools, trig};
use crate::rewrite::Rewrite;

fn definition(ctx: &Ctx<'_>, f: FunctionId) -> Option<cedar_kernel::Implementation> {
    let key = ctx.registry().property_key("elementary_definition")?;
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
        f: FunctionId,
        args: &[Expr],
        left: &mut usize,
    ) -> Result<bool, Error> {
        if *left == 0 {
            return Ok(false);
        }
        *left -= 1;
        if definition(ctx, f).is_some() {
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
                    && contains(ctx, function, arguments, left)?
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }
    contains(tools.ctx, f, args, &mut 64)
}

fn unfold(ctx: &Ctx<'_>, node: Expr, left: &mut usize) -> Result<Expr, Error> {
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
    if let Some(define) = definition(ctx, function) {
        let args = arguments
            .iter()
            .copied()
            .map(Value::Expr)
            .collect::<Vec<_>>();
        return match define(ctx, &args)? {
            Value::Expr(value) => unfold(ctx, value, left),
            _ => Ok(node),
        };
    }
    if !arithmetic(function) {
        return Ok(node);
    }
    let args = arguments
        .iter()
        .map(|&argument| unfold(ctx, argument, left))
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
    let unfolded = match unfold(ctx, node, &mut 64) {
        Err(error) if matches!(error.kind, cedar_kernel::ErrorKind::Undefined { .. }) => {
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
