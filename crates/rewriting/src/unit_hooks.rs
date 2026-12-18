//! Expression algorithms ask the optional units plug-in about dimensional
//! meaning through registry properties, without linking to the plug-in.

use cedar_kernel::{Ctx, Error, ErrorKind, Expr, FactBits, Integer, PropertyValue, Value};

pub const CHECK_CALCULUS: &str = "unit_check_calculus";
pub const COHERENT_READING: &str = "unit_coherent_reading";
pub const SOLUTION_MEMBERSHIP: &str = "unit_solution_membership";

fn hook<'w>(ctx: &Ctx<'w>, key: &str) -> Option<cedar_kernel::Implementation> {
    let carrier = ctx.registry().function("Unit")?;
    let property = ctx.registry().property_key(key)?;
    match ctx.property(carrier, property)? {
        PropertyValue::Native(hook) => Some(*hook),
        _ => None,
    }
}

#[inline]
pub fn has_slots(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(ctx.facts(e)?.bits.contains(FactBits::HAS_SLOT_VALUE))
}

/// Check the dimension of the result, if the units plug-in is registered.
pub fn check_calculus(
    ctx: &Ctx<'_>,
    value: Expr,
    variable: Expr,
    result: Expr,
    order: i64,
) -> Result<(), Error> {
    if (has_slots(ctx, value)? || has_slots(ctx, variable)?)
        && let Some(check) = hook(ctx, CHECK_CALCULUS)
    {
        check(
            ctx,
            &[
                Value::Expr(value),
                Value::Expr(variable),
                Value::Expr(result),
                Value::Integer(Integer::from_i64(order)),
            ],
        )?;
    }
    Ok(())
}

pub fn coherent_reading(ctx: &Ctx<'_>, value: Expr) -> Result<Expr, Error> {
    if has_slots(ctx, value)?
        && let Some(read) = hook(ctx, COHERENT_READING)
        && let Value::Expr(reading) = read(ctx, &[Value::Expr(value)])?
    {
        return Ok(reading);
    }
    Ok(value)
}

pub fn solution_membership(
    ctx: &Ctx<'_>,
    value: Expr,
    unknown: Expr,
) -> Result<Option<Expr>, Error> {
    if (has_slots(ctx, value)? || has_slots(ctx, unknown)?)
        && let Some(member) = hook(ctx, SOLUTION_MEMBERSHIP)
        && let Value::Expr(condition) = member(ctx, &[Value::Expr(value), Value::Expr(unknown)])?
    {
        return Ok(Some(condition));
    }
    Ok(None)
}

pub fn is_dimension_error(error: &Error) -> bool {
    matches!(&error.kind, ErrorKind::InvalidArgument { parameter } if parameter == "dimension")
}
