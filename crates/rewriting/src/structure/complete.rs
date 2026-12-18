//! Whether an expression is a complete answer: no part of it is the
//! unevaluated result of an operation that found no method (`integrate`
//! returning its integral unevaluated, `solve` its remaining equations).
//!
//! Such results are calls of functions registered with the property
//! [`UNEVALUATED_OPERATION`]. A partial answer is usually a piecewise value
//! with such a branch; the walk enters every branch, every guard, and
//! every argument, and forces pending values.

use verin_kernel::{Ctx, Error, Expr, IdSet, NodeView};

/// The registry property that marks a function whose calls are an
/// operation's unevaluated result.
pub const UNEVALUATED_OPERATION: &str = "unevaluated_operation";

/// `true` when no part of `e` is an unevaluated operation result. Each
/// distinct node is visited once.
pub fn is_complete(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    let Some(key) = ctx.registry().property_key(UNEVALUATED_OPERATION) else {
        // No area registers an unevaluated operation result.
        return Ok(true);
    };
    let mut seen = IdSet::default();
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if !seen.insert(e) {
            continue;
        }
        if seen.len() % 1024 == 0 {
            ctx.check()?;
        }
        match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } => {
                if ctx.registry().property(function, key).is_some() {
                    return Ok(false);
                }
                stack.extend_from_slice(arguments);
            }
            NodeView::Apply { head, arguments } => {
                stack.push(head);
                stack.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, conditions } => {
                stack.push(value);
                stack.extend_from_slice(conditions);
            }
            NodeView::Lambda { body, .. } | NodeView::Operator { formula: body, .. } => {
                stack.push(body)
            }
            NodeView::Pending(_) => stack.push(ctx.force(e)?),
            NodeView::Integer(_)
            | NodeView::Rational(_)
            | NodeView::Symbol(_)
            | NodeView::Function(_)
            | NodeView::Slot(_) => {}
        }
    }
    Ok(true)
}
