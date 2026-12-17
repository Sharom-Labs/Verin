//! Unit atoms, for every form. A plug-in (`cedar-units`) registers its unit
//! head with the `unit_name` property, which gives an atom's symbol; this
//! crate knows nothing else about units.
//!
//! Units are found cheaply: a node without any registered fact slot value
//! (every unit-free node) is never looked at further.

use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, FactBits, NodeView, PropertyValue, Value};

/// The property a unit head carries.
const UNIT_NAME: &str = "unit_name";

/// Whether anything in `e` carries a registered slot value: checked once
/// per print, so unit-free printing never looks at units again.
#[inline]
pub(crate) fn anywhere(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(ctx.facts(e)?.bits.contains(FactBits::HAS_SLOT_VALUE))
}

/// Whether `e` may be or hold a unit: it carries a registered slot value.
#[inline]
pub(crate) fn may_have_units(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(!ctx.facts(e)?.slots.is_empty())
}

/// The symbol of a unit atom (`kg`), or `None` for anything else.
pub(crate) fn unit_name(ctx: &Ctx<'_>, e: Expr) -> Result<Option<String>, Error> {
    let NodeView::Call { function, .. } = ctx.view(e)? else {
        return Ok(None);
    };
    let Some(key) = ctx.registry().property_key(UNIT_NAME) else {
        return Ok(None);
    };
    let Some(PropertyValue::Native(name)) = ctx.property(function, key) else {
        return Ok(None);
    };
    match name(ctx, &[Value::Expr(e)])? {
        Value::Text(text) => Ok(Some(text)),
        _ => Ok(None),
    }
}

/// A unit atom, or a unit atom to a number: a factor that prints inside
/// the unit brackets.
pub(crate) fn is_unit_factor(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    if !may_have_units(ctx, e)? {
        return Ok(false);
    }
    let base = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments: [base, exponent],
        } if function == BuiltinFunction::Power.id() => {
            if !matches!(
                ctx.view(*exponent)?,
                NodeView::Integer(_) | NodeView::Rational(_)
            ) {
                return Ok(false);
            }
            *base
        }
        _ => e,
    };
    Ok(unit_name(ctx, base)?.is_some())
}

/// A product split into its scalar factors and its unit factors.
pub(crate) struct UnitSplit {
    pub(crate) scalars: Vec<Expr>,
    pub(crate) units: Vec<Expr>,
}

/// Splits product factors into the scalar part and the unit factors, in
/// their order. `None` when no factor is a unit.
pub(crate) fn split_units(ctx: &Ctx<'_>, factors: &[Expr]) -> Result<Option<UnitSplit>, Error> {
    let mut scalars = Vec::with_capacity(factors.len());
    let mut units = Vec::with_capacity(factors.len());
    for &factor in factors {
        if is_unit_factor(ctx, factor)? {
            units.push(factor);
        } else {
            scalars.push(factor);
        }
    }
    Ok((!units.is_empty()).then_some(UnitSplit { scalars, units }))
}
