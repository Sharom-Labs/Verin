//! An explicit kind assertion on a quantity whose dimension is known.

use verin_kernel::{
    Construction, Ctx, Decorations, Error, Expr, FunctionDescriptor, FunctionId,
    FunctionProperties, Integer, NodeView, RegistrationError, RegistryBuilder, RuleOutcome,
};

use crate::{
    checks::mismatch,
    conversion::Signature,
    kinds::{self, Kind},
    quantities,
};

pub(crate) const NAME: &str = "QuantityAsKind";

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    let id = builder.function(FunctionDescriptor {
        name: NAME.into(),
        decorations: Decorations::default(),
        arity: Some(2),
        properties: FunctionProperties::default(),
        construct: Some(validate),
        facts: Some(|ctx, _, args| {
            ctx.facts(args[0])
                .map(|facts| facts.into_owned())
                .unwrap_or_default()
        }),
    })?;
    let key = builder.property_key("unit_kind_name");
    builder.function_property(
        id,
        key,
        verin_kernel::PropertyValue::Native(|ctx, args| {
            let [verin_kernel::Value::Expr(e)] = args else {
                return Ok(verin_kernel::Value::Nothing);
            };
            Ok(
                read(ctx, *e)?.map_or(verin_kernel::Value::Nothing, |(_, kind)| {
                    verin_kernel::Value::Text(kind.name.into())
                }),
            )
        }),
    )
}

pub(crate) fn is_head(ctx: &Ctx<'_>, function: FunctionId) -> bool {
    ctx.registry().function(NAME) == Some(function)
}

pub(crate) fn read(ctx: &Ctx<'_>, e: Expr) -> Result<Option<(Expr, &'static Kind)>, Error> {
    if let NodeView::Call {
        function,
        arguments: [value, code],
    } = ctx.view(e)?
        && is_head(ctx, function)
    {
        return Ok(Some((*value, kind_code(ctx, *code)?)));
    }
    Ok(None)
}

fn kind_code(ctx: &Ctx<'_>, code: Expr) -> Result<&'static Kind, Error> {
    if let NodeView::Integer(integer) = ctx.view(code)?
        && let Some(kind) = integer.to_i64().and_then(kinds::from_code)
    {
        return Ok(kind);
    }
    Err(mismatch(
        "as_kind needs a quantity kind, such as units.torque".into(),
    ))
}

fn validate(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let [value, code] = c.arguments() else {
        unreachable!("fixed arity")
    };
    let kind = kind_code(ctx, *code)?;
    let from = Signature::of(ctx, *value)?;
    let target = Signature::of_kind(kind);
    from.require_compatible(&target)?;
    if kind.name == "temperature" && from.group == crate::catalogue::Group::TemperatureDifference {
        return Err(mismatch(
            "a temperature difference is not an absolute temperature".into(),
        ));
    }
    if from == target {
        return Ok(RuleOutcome::Replace(*value));
    }
    Ok(RuleOutcome::Keep)
}

pub(crate) fn as_kind(ctx: &Ctx<'_>, value: Expr, set: Expr) -> Result<Expr, Error> {
    let kind = quantities::kind_of_set(ctx, set)?
        .ok_or_else(|| mismatch("as_kind needs a quantity kind, such as units.torque".into()))?;
    if kind.group == crate::catalogue::Group::TemperatureDifference
        && Signature::of(ctx, value)?.group != kind.group
    {
        return Err(mismatch(
            "an absolute temperature is not a difference; subtract a reference temperature".into(),
        ));
    }
    with_kind(ctx, value, kind)
}

pub(crate) fn with_kind(ctx: &Ctx<'_>, value: Expr, kind: &Kind) -> Result<Expr, Error> {
    let head = ctx
        .registry()
        .function(NAME)
        .ok_or_else(crate::atoms::not_registered)?;
    let code = ctx.integer(Integer::from_i64(kinds::code(kind)))?;
    ctx.construct(head, &[value, code])
}
