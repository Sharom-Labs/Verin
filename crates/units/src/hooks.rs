//! Dimension contracts that expression algorithms call through the registry.

use crate::{
    atoms,
    checks::{self, dimension_of},
    conversion, quantities,
};
use verin_kernel::{Ctx, Error, Expr, RegistrationError, RegistryBuilder};

/// Check the output dimension of an ordinary differentiation or integration.
/// Zero is polymorphic. Unregistered units or unit-free inputs need no check.
fn check_calculus_dimension(
    ctx: &Ctx<'_>,
    value: Expr,
    variable: Expr,
    result: Expr,
    order: i64,
) -> Result<(), Error> {
    let value_dimension = dimension_of(ctx, value)?;
    let variable_dimension = dimension_of(ctx, variable)?;
    if value_dimension.is_none() && variable_dimension.is_none() {
        return Ok(());
    }
    let checked = ctx.force(result)?;
    let checked = if let verin_kernel::NodeView::Guarded { value, .. } = ctx.view(checked)? {
        value
    } else {
        checked
    };
    if checks::is_zero(ctx, checked)? {
        return Ok(());
    }
    let delta = variable_dimension
        .unwrap_or_default()
        .power(order, 1)
        .filter(|dimension| dimension.to_fact().is_some())
        .ok_or_else(|| {
            checks::mismatch("the requested calculus dimension is out of range".into())
        })?;
    let expected = value_dimension.unwrap_or_default().multiply(delta);
    let actual = dimension_of(ctx, checked)?.unwrap_or_default();
    if expected != actual {
        return Err(checks::mismatch(format!(
            "calculus result has dimension {actual}; expected {expected}"
        )));
    }
    Ok(())
}

/// Express a quantity as its numerical reading in coherent SI units.
/// Used by algorithms that need a dimensionless operand, such as `log`.
fn coherent_reading(ctx: &Ctx<'_>, value: Expr) -> Result<Expr, Error> {
    conversion::si_coefficient(ctx, value)
}

/// Domain restriction for a solution candidate. `None` leaves ordinary
/// (non-quantity) domain membership to the solver's usual path.
fn solution_membership(ctx: &Ctx<'_>, value: Expr, unknown: Expr) -> Result<Option<Expr>, Error> {
    use verin_kernel::{BuiltinFunction as B, NodeView};
    if dimension_of(ctx, value)?.is_none() && dimension_of(ctx, unknown)?.is_none() {
        return Ok(None);
    }
    if !checks::is_zero(ctx, value)?
        && conversion::Signature::of(ctx, unknown)?
            .require_compatible(&conversion::Signature::of(ctx, value)?)
            .is_err()
    {
        return Ok(Some(ctx.construct_builtin(B::False, &[])?));
    }
    if let NodeView::Symbol(id) = ctx.view(unknown)?
        && let Some(domain) = ctx.symbol_definition(id)?.domain
        && quantities::kind_of_set(ctx, domain)?.is_some()
        && let NodeView::Call {
            arguments: [_, values],
            ..
        } = ctx.view(domain)?
    {
        let number = coherent_reading(ctx, value)?;
        return Ok(Some(ctx.construct_builtin(B::Element, &[number, *values])?));
    }
    Ok(None)
}

pub(crate) fn register(
    builder: &mut RegistryBuilder,
    carrier: verin_kernel::FunctionId,
) -> Result<(), RegistrationError> {
    use verin_kernel::{PropertyValue, Value};
    use verin_rewriting::unit_hooks as hooks;
    let check = builder.property_key(hooks::CHECK_CALCULUS);
    builder.function_property(
        carrier,
        check,
        PropertyValue::Native(|ctx, args| {
            let [
                Value::Expr(value),
                Value::Expr(variable),
                Value::Expr(result),
                Value::Integer(order),
            ] = args
            else {
                return Err(atoms::not_registered());
            };
            let order = order
                .to_i64()
                .filter(|&order| (-i64::from(u32::MAX)..=1).contains(&order))
                .ok_or_else(|| {
                    checks::mismatch("the requested calculus order is out of range".into())
                })?;
            check_calculus_dimension(ctx, *value, *variable, *result, order)?;
            Ok(Value::Nothing)
        }),
    )?;
    let reading = builder.property_key(hooks::COHERENT_READING);
    builder.function_property(
        carrier,
        reading,
        PropertyValue::Native(|ctx, args| {
            let [Value::Expr(value)] = args else {
                return Err(atoms::not_registered());
            };
            Ok(Value::Expr(coherent_reading(ctx, *value)?))
        }),
    )?;
    let membership = builder.property_key(hooks::SOLUTION_MEMBERSHIP);
    builder.function_property(
        carrier,
        membership,
        PropertyValue::Native(|ctx, args| {
            let [Value::Expr(value), Value::Expr(unknown)] = args else {
                return Err(atoms::not_registered());
            };
            Ok(solution_membership(ctx, *value, *unknown)?.map_or(Value::Nothing, Value::Expr))
        }),
    )
}
