//! The structural operations: free symbols, operation counts,
//! substitution, and lifting repeated parts.

use std::fmt::Write as _;

use verin_kernel::{Ctx, Error, ErrorKind, Expr, RegistrationError, RegistryBuilder, Value};

use super::{expression, invalid};
use crate::structure::{
    free_symbols, incomplete_parts, is_complete, lift_repeated, operation_count, substitute,
    substitute_exact,
};

pub(super) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.operation("free_symbols", free_symbols_operation)?;
    builder.operation_with_structural_query("is_complete", is_complete_operation)?;
    builder.operation_with_structural_query("incomplete_parts", incomplete_parts_operation)?;
    builder.operation("describe", describe_operation)?;
    builder.operation("operation_count", operation_count_operation)?;
    builder.operation_with_structural_query("substitute", substitute_operation)?;
    builder.operation("substitute_exact", substitute_exact_operation)?;
    builder.operation("lift_repeated", lift_repeated_operation)
}

fn free_symbols_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [e] = arguments else {
        return Err(invalid("expression", "free_symbols takes an expression"));
    };
    let symbols = free_symbols(ctx, expression(e, "expression")?)?;
    Ok(Value::List(symbols.into_iter().map(Value::Expr).collect()))
}

fn is_complete_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [e] = arguments else {
        return Err(invalid("expression", "is_complete takes an expression"));
    };
    Ok(Value::Bool(is_complete(ctx, expression(e, "expression")?)?))
}

fn incomplete_parts_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [e] = arguments else {
        return Err(invalid(
            "expression",
            "incomplete_parts takes an expression",
        ));
    };
    Ok(Value::List(
        incomplete_parts(ctx, expression(e, "expression")?)?
            .into_iter()
            .map(|entry| {
                Value::List(vec![
                    Value::Expr(entry.part),
                    Value::Text(entry.reason),
                    Value::Text(entry.hint),
                ])
            })
            .collect(),
    ))
}

fn describe_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [e] = arguments else {
        return Err(invalid("expression", "describe takes an expression"));
    };
    let print = |value| match ctx.call_named("to_text", &[value, Value::Nothing])? {
        Value::Text(text) => Ok(text),
        _ => Err(Error::new(
            ErrorKind::Internal,
            "to_text did not return text",
        )),
    };
    let mut text = print(e.clone())?;
    for entry in incomplete_parts(ctx, expression(e, "expression")?)? {
        let part = print(Value::Expr(entry.part))?;
        write!(
            text,
            "\nIncomplete: {part} ({}). {}",
            entry.reason, entry.hint
        )
        .expect("write to String");
    }
    Ok(Value::Text(text))
}

fn operation_count_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [e, unique] = arguments else {
        return Err(invalid(
            "expression",
            "operation_count takes an expression and unique",
        ));
    };
    let Value::Bool(unique) = unique else {
        return Err(invalid("unique", "expected true or false"));
    };
    let count = operation_count(ctx, expression(e, "expression")?, *unique)?;
    Ok(Value::Integer(count))
}

/// The `[from, to]` pairs of a mapping argument.
fn pairs(value: &Value) -> Result<Vec<(Expr, Expr)>, Error> {
    let Value::List(items) = value else {
        return Err(invalid("replacements", "expected a mapping"));
    };
    items
        .iter()
        .map(|item| match item {
            Value::List(pair) => match pair.as_slice() {
                [from, to] => Ok((
                    expression(from, "replacements")?,
                    expression(to, "replacements")?,
                )),
                _ => Err(invalid("replacements", "expected pairs from: to")),
            },
            _ => Err(invalid("replacements", "expected pairs from: to")),
        })
        .collect()
}

fn substitute_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [e, replacements] = arguments else {
        return Err(invalid(
            "replacements",
            "substitute takes an expression and replacements",
        ));
    };
    let e = expression(e, "expression")?;
    let replacements = pairs(replacements)?;
    // A composite pattern need not survive expansion. Only substitute
    // symbols on the compact form, expanding the (often constant) result.
    if let Some(p) = verin_algebra::compact(ctx, e)?
        && replacements
            .iter()
            .all(|(from, _)| matches!(ctx.view(*from), Ok(verin_kernel::NodeView::Symbol(_))))
    {
        let result = substitute(ctx, p, &replacements)?;
        return ctx.call_named("expand", &[Value::Expr(result)]);
    }
    Ok(Value::Expr(substitute(ctx, ctx.force(e)?, &replacements)?))
}

fn substitute_exact_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [e, replacements] = arguments else {
        return Err(invalid(
            "replacements",
            "substitute_exact takes an expression and replacements",
        ));
    };
    let e = expression(e, "expression")?;
    Ok(Value::Expr(substitute_exact(
        ctx,
        e,
        &pairs(replacements)?,
    )?))
}

fn lift_repeated_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [e] = arguments else {
        return Err(invalid("expression", "lift_repeated takes an expression"));
    };
    Ok(lift_repeated(ctx, expression(e, "expression")?)?.to_value())
}
