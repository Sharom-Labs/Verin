//! Structural completeness of answers, including unevaluated subparts of a
//! piecewise answer. The same walk serves the predicate and diagnostics.

use std::ops::ControlFlow;

use verin_kernel::{Ctx, Error, ErrorKind, Expr, IdSet, NodeView, PropertyValue, Value};

/// The registry property that marks a function whose calls are an
/// operation's unevaluated result.
pub const UNEVALUATED_OPERATION: &str = "unevaluated_operation";

/// A concluded outcome whose children describe the original problem and
/// the supporting evidence, not unfinished parts of the answer.
pub const COMPLETE_OUTCOME: &str = "complete_outcome";

/// `true` when no part of `e` is an unevaluated operation result.
pub fn is_complete(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(visit(ctx, e, |_, _, _| ControlFlow::Break(()))?.is_continue())
}

pub(crate) const NO_METHOD: &str = "no_method";
pub(crate) const NO_METHOD_HINT: &str =
    "Try supplying assumptions or reformulating the unevaluated part.";

/// Each distinct incomplete part, in expression order, with its diagnostics.
pub(crate) struct Part {
    pub part: Expr,
    pub reason: String,
    pub hint: String,
}

impl Part {
    pub(crate) fn attempts(&self, ctx: &Ctx<'_>) -> Result<Vec<Value>, Error> {
        // Areas may expose exact search diagnostics without attaching
        // mutable state to expression handles or to the frozen kernel.
        if self.reason == NO_METHOD
            && let NodeView::Call {
                function,
                arguments: [_, _],
            } = ctx.view(self.part)?
            && Some(function) == ctx.registry().function("integral")
            && let Some(op) = ctx.operation("_integral_attempts")
            && let Value::List(attempts) = ctx.call(op, &[Value::Expr(self.part)])?
        {
            return Ok(attempts);
        }
        Ok(Vec::new())
    }

    pub(crate) fn into_value(self, ctx: &Ctx<'_>) -> Result<Value, Error> {
        let attempts = self.attempts(ctx)?;
        Ok(Value::List(vec![
            Value::Expr(self.part),
            Value::Text(self.reason),
            Value::Text(self.hint),
            Value::List(attempts),
        ]))
    }
}

pub(crate) fn incomplete_parts(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<Part>, Error> {
    let mut parts = Vec::new();
    let _ = visit(ctx, e, |part, reason, hint| {
        parts.push(Part {
            part,
            reason: reason.into(),
            hint: hint.into(),
        });
        ControlFlow::Continue(())
    })?;
    Ok(parts)
}

fn visit(
    ctx: &Ctx<'_>,
    root: Expr,
    mut incomplete: impl FnMut(Expr, &str, &str) -> ControlFlow<()>,
) -> Result<ControlFlow<()>, Error> {
    let Some(key) = ctx.registry().property_key(UNEVALUATED_OPERATION) else {
        return Ok(ControlFlow::Continue(()));
    };
    let complete_key = ctx.registry().property_key(COMPLETE_OUTCOME);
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
                if complete_key.is_some_and(|k| {
                    matches!(
                        ctx.registry().property(function, k),
                        Some(PropertyValue::Flag(true))
                    )
                }) {
                    continue;
                }
                if let Some(property) = ctx.registry().property(function, key) {
                    if let Some(best) = ctx.incomplete_best_info(e)? {
                        if incomplete(e, best.reason, best.hint).is_break() {
                            return Ok(ControlFlow::Break(()));
                        }
                        // The operation published one sound, unfinished answer.
                        // Its internal structure is not a list of failed attempts.
                        continue;
                    }
                    let (reason, hint) = match property {
                        PropertyValue::Text(reason) if reason == "time_limit" => (
                            "time_limit",
                            "Try the call again with a larger time budget or scope time limit.",
                        ),
                        PropertyValue::Text(reason) if reason == "memory_limit" => (
                            "memory_limit",
                            "Try the call again with a larger memory budget or scope memory limit.",
                        ),
                        PropertyValue::Text(reason) if reason == "branch_limit" => {
                            ("branch_limit", "Try again with a larger maximum_branches.")
                        }
                        PropertyValue::Text(reason) if reason == "interrupted" => (
                            "interrupted",
                            "Try the call again when it can run to completion.",
                        ),
                        _ => (NO_METHOD, NO_METHOD_HINT),
                    };
                    if incomplete(e, reason, hint).is_break() {
                        return Ok(ControlFlow::Break(()));
                    }
                    // A resource marker owns its diagnostic inputs, which
                    // may themselves describe work that never started.
                    if reason != NO_METHOD {
                        continue;
                    }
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
            // Observe the result without stripping presentation metadata:
            // a valid best-so-far value can still carry a limit reason.
            NodeView::Pending(_) => match ctx.force_tree(e) {
                Ok(observed) => stack.push(observed),
                Err(Error {
                    kind:
                        ErrorKind::Incomplete {
                            expression: part, ..
                        },
                    ..
                }) => stack.push(part),
                Err(error) => return Err(error),
            },
            NodeView::Integer(_)
            | NodeView::Rational(_)
            | NodeView::Symbol(_)
            | NodeView::Function(_)
            | NodeView::Slot(_) => {}
        }
    }
    Ok(ControlFlow::Continue(()))
}
