//! Dispatch adapters for the shared operator schema.

use verin_kernel::{Ctx, Error, NodeView, RegistrationError, RegistryBuilder, Value};

pub(super) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.operation("operator.from_formula", from_formula)?;
    builder.operation("operator.apply", apply)?;
    builder.operation("operator.is_linear", is_linear)?;
    Ok(())
}

fn from_formula(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let (formula, name) = match arguments {
        [Value::Expr(formula)] | [Value::Expr(formula), Value::Nothing] => (*formula, None),
        [Value::Expr(formula), Value::Text(name)] => (*formula, Some(name.as_str())),
        _ => {
            return Err(crate::functions::invalid(
                "f",
                "a unary formula and an optional name are required",
            ));
        }
    };
    ctx.build_operator(name, formula).map(Value::Expr)
}

fn apply(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(operator), Value::Expr(f)] = arguments else {
        return Err(crate::functions::invalid(
            "operator",
            "an operator and one function are required",
        ));
    };
    let mut head = *operator;
    loop {
        match ctx.view(head)? {
            NodeView::Operator { .. } => break,
            NodeView::Guarded { value, .. } => head = value,
            _ => {
                return Err(crate::functions::invalid(
                    "operator",
                    "the receiver must be an operator",
                ));
            }
        }
    }
    ctx.apply(*operator, &[*f]).map(Value::Expr)
}

fn is_linear(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(operator)] = arguments else {
        return Err(crate::functions::invalid(
            "operator",
            "linearity takes an operator",
        ));
    };
    ctx.operator_linearity(*operator).map(Value::Truth)
}
