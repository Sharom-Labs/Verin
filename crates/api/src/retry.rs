//! Explicit evaluation may continue a stopped computation. Merely printing
//! or inspecting the same expression never dispatches its invocation.

use verin_kernel::{Ctx, Error, Expr, NodeView, Value};

use crate::{CallOutcome, RewritingOperations, run_operation};

/// Replace retryable markers, not their already-computed siblings. A parsed
/// marker is data: only the supported mathematical calls below can run,
/// with their arguments checked by the normal operation dispatch.
#[doc(hidden)]
pub fn retry_incomplete(ctx: &Ctx<'_>, value: Expr) -> Result<Expr, Error> {
    let parts = if ctx.recording() {
        let mut settings = ctx.settings().clone();
        std::sync::Arc::make_mut(&mut settings).recording = false;
        ctx.with_settings(settings, |ctx| {
            ctx.incomplete_parts(value, Default::default())
        })?
    } else {
        ctx.incomplete_parts(value, Default::default())?
    };
    let mut replacements = Vec::new();
    for entry in parts {
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(entry.part)?
        else {
            continue;
        };
        let Some(invocation) = verin_incomplete::view(ctx, entry.part, function, arguments)? else {
            continue;
        };
        let expr = |e| Value::Expr(e);
        let args = match (invocation.name.as_str(), invocation.inputs) {
            ("factor", [remainder]) => vec![expr(*remainder)],
            ("integrate", [integrand, variable, _]) => {
                let Some(method) = invocation.input_text(ctx, 2)? else {
                    continue;
                };
                vec![expr(*integrand), expr(*variable), Value::Text(method)]
            }
            ("simplify", [_, payload]) => {
                let Some(args) = verin_incomplete::read_resume(ctx, *payload)? else {
                    continue;
                };
                args
            }
            ("simplify", [best]) => vec![
                expr(*best),
                Value::Nothing,
                Value::Nothing,
                Value::Text("passes".into()),
                Value::Nothing,
                Value::Nothing,
            ],
            _ => continue,
        };
        let Some(id) = ctx.operation(&invocation.name) else {
            continue;
        };
        match run_operation(ctx, id, &args, Default::default())? {
            CallOutcome::Value(Value::Expr(result)) | CallOutcome::Incomplete(result) => {
                if result != entry.part {
                    replacements.push((entry.part, result));
                }
            }
            _ => continue,
        }
    }
    if replacements.is_empty() {
        Ok(value)
    } else {
        ctx.substitute_exact(value, &replacements, Default::default())
    }
}

/// Evaluate a deferred value once, or explicitly continue a value that
/// was already stopped when the caller requested evaluation.
#[doc(hidden)]
pub fn evaluate_incomplete(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    if ctx.is_deferred(e)? {
        ctx.force_tree(e)
    } else {
        retry_incomplete(ctx, ctx.force_tree(e)?)
    }
}
