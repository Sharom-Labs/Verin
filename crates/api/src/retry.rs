//! Explicit evaluation may continue a stopped computation. Merely printing
//! or inspecting the same expression never dispatches its invocation.

use verin_kernel::{Ctx, Error, Expr, IncompletePart, NodeView, Value};

use crate::{
    CallOutcome, CallResultKind, RewritingOperations, operation_signature, run_intrinsic,
    run_observing_operation,
};

fn invocation<'w>(
    ctx: &Ctx<'w>,
    part: Expr,
) -> Result<Option<verin_incomplete::Invocation<'w>>, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(part)?
    else {
        return Ok(None);
    };
    verin_incomplete::view(ctx, part, function, arguments)
}

fn retry_call(ctx: &Ctx<'_>, part: Expr, value_result: bool) -> Result<Option<CallOutcome>, Error> {
    let Some(invocation) = invocation(ctx, part)? else {
        return Ok(None);
    };
    let name = invocation.name.as_str();
    let signature = operation_signature(name);
    if !matches!(name, "evaluate" | "rational")
        && signature.is_none_or(|sig| !value_result && sig.result != CallResultKind::Expression)
    {
        return Ok(None);
    }
    let args = if let Some(payload) = invocation.resume_payload(ctx)? {
        let Some(args) = verin_incomplete::read_resume(ctx, payload)? else {
            return Ok(None);
        };
        args
    } else {
        match (name, invocation.inputs) {
            ("evaluate", [e]) => return crate::evaluate_outcome(ctx, "evaluate", *e).map(Some),
            ("rational", [n, d]) => {
                let (NodeView::Integer(n), NodeView::Integer(d)) = (ctx.view(*n)?, ctx.view(*d)?)
                else {
                    return Ok(None);
                };
                vec![Value::Integer(n.clone()), Value::Integer(d.clone())]
            }
            ("factor", [remainder]) => vec![Value::Expr(*remainder)],
            ("integrate", [integrand, variable, _, over @ ..]) if over.len() < 2 => {
                let Some(method) = invocation.input_text(ctx, 2)? else {
                    return Ok(None);
                };
                vec![
                    Value::Expr(*integrand),
                    Value::Expr(*variable),
                    Value::Text(method),
                    over.first().map_or(Value::Nothing, |&e| Value::Expr(e)),
                ]
            }
            ("simplify", [best]) => vec![
                Value::Expr(*best),
                Value::Nothing,
                Value::Nothing,
                Value::Text("passes".into()),
                Value::Nothing,
                Value::Nothing,
            ],
            _ => {
                let Some(signature) = signature else {
                    return Ok(None);
                };
                let Some(args) = crate::incomplete::compact_arguments(
                    ctx,
                    signature.parameters,
                    invocation.inputs,
                )?
                else {
                    return Ok(None);
                };
                args
            }
        }
    };
    if name == "rational" {
        let [Value::Integer(numerator), Value::Integer(denominator)] = &args[..] else {
            return Ok(None);
        };
        return run_intrinsic(ctx, name, &args, Default::default(), |ctx| {
            rational(ctx, numerator, denominator).map(Value::Expr)
        })
        .map(Some);
    }
    let Some(id) = ctx.operation(name) else {
        return Ok(None);
    };
    run_observing_operation(ctx, id, &args, Default::default()).map(Some)
}

/// Exact rational construction, shared with the budgeted binding constructor.
#[doc(hidden)]
pub fn rational(
    ctx: &Ctx<'_>,
    numerator: &verin_kernel::Integer,
    denominator: &verin_kernel::Integer,
) -> Result<Expr, Error> {
    if denominator.is_zero() {
        let numerator = ctx.integer(numerator.clone())?;
        let denominator = ctx.integer(denominator.clone())?;
        let reciprocal = ctx.power(
            denominator,
            ctx.integer(verin_kernel::Integer::from_i64(-1))?,
        )?;
        return ctx.multiply(numerator, reciprocal);
    }
    let value = verin_kernel::Rational::new(numerator.clone(), denominator.clone(), ctx.run())?;
    ctx.rational(value)
}

/// Explicit evaluation may yield the original operation's non-expression
/// result when the marker is the whole value, not a subexpression.
#[doc(hidden)]
pub fn retry_value(ctx: &Ctx<'_>, part: Expr) -> Result<Option<(CallOutcome, String)>, Error> {
    let Some(invocation) = invocation(ctx, part)? else {
        return Ok(None);
    };
    if operation_signature(&invocation.name).is_some_and(|s| s.result != CallResultKind::Expression)
    {
        return Ok(retry_call(ctx, part, true)?.map(|outcome| (outcome, invocation.name)));
    }
    Ok(None)
}

/// Replace retryable markers, not their already-computed siblings. A parsed
/// marker is data: only the supported mathematical calls below can run,
/// with their arguments checked by the normal operation dispatch.
#[doc(hidden)]
pub fn retry_incomplete(ctx: &Ctx<'_>, value: Expr) -> Result<Expr, Error> {
    // Use unwrapped dispatch: if inspecting the input runs out of time,
    // the caller must report a stopped evaluation, not a stopped inspection.
    let inspect = |ctx: &Ctx<'_>| ctx.call_named("incomplete_parts", &[Value::Expr(value)]);
    let parts = if ctx.recording() {
        let mut settings = ctx.settings().clone();
        std::sync::Arc::make_mut(&mut settings).recording = false;
        ctx.with_settings(settings, inspect)?
    } else {
        inspect(ctx)?
    };
    let mut replacements = Vec::new();
    for part in crate::into_list("incomplete_parts", parts)? {
        let entry = IncompletePart::from_value("incomplete_parts", part)?;
        let Some(result) = retry_call(ctx, entry.part, false)? else {
            continue;
        };
        match result {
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
