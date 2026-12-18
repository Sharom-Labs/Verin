//! A rounded-number plug-in handles arithmetic before symbolic rules can
//! cancel or collect its operands. Exact scalar construction knows only
//! this registry property, not the number's node representation.

use verin_kernel::{Ctx, Error, Expr, FunctionId, NodeKind, PropertyValue, Value};

#[cold]
pub(crate) fn arithmetic(
    ctx: &Ctx<'_>,
    operation: &'static str,
    args: &[Expr],
) -> Result<Option<Expr>, Error> {
    with_hook(ctx, args, || Ok(Value::Text(operation.into())))
}

#[cold]
pub fn function(ctx: &Ctx<'_>, function: FunctionId, args: &[Expr]) -> Result<Option<Expr>, Error> {
    with_hook(ctx, args, || ctx.function_value(function).map(Value::Expr))
}

fn with_hook(
    ctx: &Ctx<'_>,
    args: &[Expr],
    operation: impl FnOnce() -> Result<Value, Error>,
) -> Result<Option<Expr>, Error> {
    let Some(key) = ctx.registry().property_key("rounded_arithmetic") else {
        return Ok(None);
    };
    for &argument in args {
        if let NodeKind::Call(function) = ctx.node_kind(argument)?
            && let Some(PropertyValue::Native(hook)) = ctx.property(function, key)
        {
            let mut input = Vec::with_capacity(args.len() + 1);
            input.push(operation()?);
            input.extend(args.iter().copied().map(Value::Expr));
            return match hook(ctx, &input)? {
                Value::Expr(expression) => Ok(Some(expression)),
                _ => Ok(None),
            };
        }
    }
    Ok(None)
}
