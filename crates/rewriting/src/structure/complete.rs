//! Structural completeness of answers, including unevaluated subparts of a
//! piecewise answer. The same walk serves the predicate and diagnostics.

use std::ops::ControlFlow;

use verin_kernel::{Ctx, Error, Expr, IdSet, NodeView};

/// The registry property that marks a function whose calls are an
/// operation's unevaluated result.
pub const UNEVALUATED_OPERATION: &str = "unevaluated_operation";

/// `true` when no part of `e` is an unevaluated operation result.
pub fn is_complete(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(visit(ctx, e, |_| ControlFlow::Break(()))?.is_continue())
}

pub(crate) const NO_METHOD: &str = "no_method";
pub(crate) const NO_METHOD_HINT: &str =
    "Try supplying assumptions or reformulating the unevaluated part.";

/// Each distinct incomplete part, in expression order, with its reason and hint.
pub(crate) struct IncompletePart {
    pub part: Expr,
    pub reason: &'static str,
    pub hint: &'static str,
}

pub(crate) fn incomplete_parts(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<IncompletePart>, Error> {
    let mut parts = Vec::new();
    let _ = visit(ctx, e, |part| {
        parts.push(IncompletePart {
            part,
            reason: NO_METHOD,
            hint: NO_METHOD_HINT,
        });
        ControlFlow::Continue(())
    })?;
    Ok(parts)
}

fn visit(
    ctx: &Ctx<'_>,
    root: Expr,
    mut incomplete: impl FnMut(Expr) -> ControlFlow<()>,
) -> Result<ControlFlow<()>, Error> {
    let Some(key) = ctx.registry().property_key(UNEVALUATED_OPERATION) else {
        return Ok(ControlFlow::Continue(()));
    };
    let mut seen = IdSet::default();
    let mut stack = vec![root];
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
                if ctx.registry().property(function, key).is_some() && incomplete(e).is_break() {
                    return Ok(ControlFlow::Break(()));
                }
                stack.extend(arguments.iter().rev().copied());
            }
            NodeView::Apply { head, arguments } => {
                stack.extend(arguments.iter().rev().copied());
                stack.push(head);
            }
            NodeView::Guarded { value, conditions } => {
                stack.extend(conditions.iter().rev().copied());
                stack.push(value);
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
    Ok(ControlFlow::Continue(()))
}
