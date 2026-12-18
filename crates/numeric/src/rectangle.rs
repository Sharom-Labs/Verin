//! Complex rectangles as two real Interval values.

use verin_kernel::{
    Construction, Ctx, Decorations, Error, FunctionDescriptor, FunctionProperties, NodeView,
    RegistrationError, RegistryBuilder, RuleOutcome, Value,
};

use crate::{invalid, value};

#[doc(hidden)]
pub const COMPLEX_INTERVAL: &str = "ComplexInterval";

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.function(FunctionDescriptor {
        name: COMPLEX_INTERVAL.into(),
        decorations: Decorations::default(),
        arity: Some(2),
        properties: FunctionProperties::default(),
        construct: Some(rule),
        facts: None,
    })?;
    Ok(())
}

fn rule(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let interval = ctx.registry().function("Interval");
    for (&part, name) in construction.arguments().iter().zip(["real", "imaginary"]) {
        if !matches!(ctx.view(part)?, NodeView::Call { function, .. } if Some(function) == interval)
        {
            return Err(invalid(
                name,
                "use an Interval for each ComplexInterval component",
            ));
        }
    }
    Ok(RuleOutcome::Keep)
}

pub(crate) fn construct(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(real), Value::Expr(imaginary)] = args else {
        return Err(invalid("real", "give a real and an imaginary Interval"));
    };
    value::build(ctx, COMPLEX_INTERVAL, &[*real, *imaginary]).map(Value::Expr)
}

pub(crate) fn real(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    component(ctx, args, 0)
}

pub(crate) fn imaginary(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    component(ctx, args, 1)
}

fn component(ctx: &Ctx<'_>, args: &[Value], index: usize) -> Result<Value, Error> {
    if let [Value::Expr(rectangle)] = args
        && let NodeView::Call {
            function,
            arguments,
        } = ctx.view(*rectangle)?
        && ctx.registry().function(COMPLEX_INTERVAL) == Some(function)
    {
        return Ok(Value::Expr(arguments[index]));
    }
    Err(invalid("rectangle", "expected a ComplexInterval"))
}
