//! `rational`: rational normalization of a whole arithmetic tree, through
//! the algebra's operations: `cancel` (lowest terms, every cancelled zero
//! kept as a guard) where the tree divides, `factor` where it is a sum
//! without division. The smaller result is proposed.

use verin_kernel::{BuiltinFunction, Error, Expr, NodeView, Value};

use super::Tools;
use crate::rewrite::Rewrite;

pub(crate) fn rational(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    root: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    if !root {
        return Ok(None);
    }
    let NodeView::Call { function, .. } = ctx.view(node)? else {
        return Ok(None);
    };
    let is_sum = function == BuiltinFunction::Add.id();
    if !is_sum
        && function != BuiltinFunction::Multiply.id()
        && function != BuiltinFunction::Power.id()
    {
        return Ok(None);
    }
    let mut candidates = Vec::new();
    if divides(tools, node)? {
        candidates.push(Rewrite::new(operation(tools, "cancel", node)?, &[]));
    } else if is_sum {
        candidates.push(Rewrite::new(operation(tools, "factor", node)?, &[]));
    }
    tools.best(node, candidates)
}

fn operation(tools: &Tools<'_, '_>, name: &str, e: Expr) -> Result<Expr, Error> {
    let ctx = tools.ctx;
    match ctx.call_named(name, &[Value::Expr(e)])? {
        Value::Expr(result) => ctx.force(result),
        _ => Ok(e),
    }
}

/// Whether a negative integer power occurs in the arithmetic tree.
fn divides(tools: &Tools<'_, '_>, e: Expr) -> Result<bool, Error> {
    let ctx = tools.ctx;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(false);
    };
    if function == BuiltinFunction::Power.id() {
        return Ok(
            matches!(ctx.view(arguments[1])?, NodeView::Integer(n) if n.is_negative())
                || divides(tools, arguments[0])?,
        );
    }
    if function == BuiltinFunction::Add.id() || function == BuiltinFunction::Multiply.id() {
        for &argument in arguments {
            if divides(tools, argument)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}
