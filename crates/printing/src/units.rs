//! Unit atoms, for every form. A plug-in (`verin-units`) registers its unit
//! head with the `unit_name` property, which gives an atom's symbol; this
//! crate knows nothing else about units.
//!
//! Units are found cheaply: a node without any registered fact slot value
//! (every unit-free node) is never looked at further.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, FactBits, NodeView, PropertyValue, Value};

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

pub(crate) struct Display {
    pub(crate) value: Expr,
    pub(crate) scale: Expr,
    pub(crate) coefficient: Expr,
}

pub(crate) fn display(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Display>, Error> {
    if !ctx.facts(e)?.bits.contains(FactBits::PRESENTATION) {
        return Ok(None);
    }
    let NodeView::Call {
        function,
        arguments: [value, scale],
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    let coefficient = ctx
        .registry()
        .property_key("unit_display_coefficient")
        .and_then(|key| ctx.property(function, key));
    Ok(match coefficient {
        Some(PropertyValue::Formula(read)) => Some(Display {
            value: *value,
            scale: *scale,
            coefficient: read(ctx, &[*value, *scale])?,
        }),
        _ => None,
    })
}

pub(crate) fn kind(ctx: &Ctx<'_>, e: Expr) -> Result<Option<(Expr, String)>, Error> {
    let NodeView::Call {
        function,
        arguments: [value, _],
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    let Some(key) = ctx.registry().property_key("unit_kind_name") else {
        return Ok(None);
    };
    let Some(PropertyValue::Native(read)) = ctx.property(function, key) else {
        return Ok(None);
    };
    Ok(match read(ctx, &[Value::Expr(e)])? {
        Value::Text(name) => Some((*value, name)),
        _ => None,
    })
}

/// An exact terminating decimal when it fits the small-integer formatter.
/// Otherwise use the ordinary exact rational printer, never rounding a reading.
pub(crate) fn decimal(ctx: &Ctx<'_>, e: Expr) -> Result<Option<String>, Error> {
    let NodeView::Rational(q) = ctx.view(e)? else {
        return Ok(None);
    };
    let Some((n, d)) = q.numerator().to_i64().zip(q.denominator().to_i64()) else {
        return Ok(None);
    };
    let d = u128::from(d.unsigned_abs());
    let n_value = u128::from(n.unsigned_abs());
    let mut rest = n_value % d;
    let mut decimals = String::new();
    for _ in 0..20 {
        rest *= 10;
        decimals.push(char::from(b'0' + (rest / d) as u8));
        rest %= d;
        if rest == 0 {
            let sign = if n < 0 { "-" } else { "" };
            return Ok(Some(format!("{sign}{}.{decimals}", n_value / d)));
        }
    }
    Ok(None)
}

/// The symbol of an absolute offset display; its unit atom remains qualified
/// in executable code, where °C and °F are not standalone unit names.
pub(crate) fn temperature_symbol(ctx: &Ctx<'_>, scale: Expr) -> Result<&'static str, Error> {
    match unit_name(ctx, scale)?.as_deref() {
        Some("celsius") => Ok("°C"),
        Some("us_customary.fahrenheit") => Ok("°F"),
        _ => Err(Error::new(
            verin_kernel::ErrorKind::Internal,
            "unknown offset display scale",
        )),
    }
}
