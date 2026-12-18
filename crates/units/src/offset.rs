//! Offset scales (°C): values are built explicitly, never by multiplying
//! (`20·celsius` raises). Once built, a temperature is stored in kelvin, so
//! ordinary arithmetic is right: k_B·T, n·R·T, and averages all work.

use verin_kernel::{Ctx, Error, ErrorKind, Expr, Integer, Rational};

use crate::atoms::{self, unit_of};
use crate::catalogue::{self, Scale};

/// The temperature `value` degrees on the offset scale `scale`:
/// `temperature_at(celsius, 20)` is `5863/20·K`.
pub fn temperature_at(ctx: &Ctx<'_>, scale: Expr, value: Expr) -> Result<Expr, Error> {
    let (factor, offset) = affine(ctx, scale)?;
    require_reading(ctx, value)?;
    let kelvin = atoms::atom(ctx, catalogue::lookup("K")?)?;
    ctx.multiply(ctx.multiply(ctx.add(value, offset)?, factor)?, kelvin)
}

/// A change of `value` degrees on the scale `scale`, with no offset:
/// `temperature_difference(celsius, 5)` is `5·K`.
pub fn temperature_difference(ctx: &Ctx<'_>, scale: Expr, value: Expr) -> Result<Expr, Error> {
    let (factor, _) = affine(ctx, scale)?;
    require_reading(ctx, value)?;
    let kelvin = atoms::atom(ctx, catalogue::lookup("K")?)?;
    let change = ctx.multiply(ctx.multiply(value, factor)?, kelvin)?;
    difference_kind(ctx, change)
}

fn difference_kind(ctx: &Ctx<'_>, change: Expr) -> Result<Expr, Error> {
    if super::checks::is_zero(ctx, change)? {
        return Ok(change);
    }
    super::tag::with_kind(ctx, change, super::kinds::lookup("temperature.difference")?)
}

/// An ordinary sum with one negated absolute temperature is a difference.
/// Work on coherent readings so the subtraction cannot retain an offset or
/// depend on the unit that two otherwise equal temperatures were written in.
pub(crate) fn temperature_sum(
    ctx: &Ctx<'_>,
    arguments: &[verin_kernel::Value],
) -> Result<verin_kernel::Value, Error> {
    use super::{catalogue::Group, conversion::Signature};
    use verin_kernel::{BuiltinFunction, NodeView, Value};
    let [Value::Expr(left), Value::Expr(right)] = arguments else {
        return Ok(Value::Nothing);
    };
    let a = Signature::of(ctx, *left)?;
    let b = Signature::of(ctx, *right)?;
    if a.dimension != super::Dimension::base(4)
        || a != b
        || a.group != Group::Plain
        || ctx.may_be_infinite(*left)?
        || ctx.may_be_infinite(*right)?
    {
        return Ok(Value::Nothing);
    }
    let negative_factor = |value| -> Result<bool, Error> {
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(value)?
        else {
            return Ok(false);
        };
        if function != BuiltinFunction::Multiply.id() {
            return Ok(false);
        }
        for &factor in arguments {
            if match ctx.view(factor)? {
                NodeView::Integer(number) => number.is_negative(),
                NodeView::Rational(number) => number.numerator().is_negative(),
                _ => false,
            } {
                return Ok(true);
            }
        }
        Ok(false)
    };
    if negative_factor(*left)? == negative_factor(*right)? {
        return Ok(Value::Nothing);
    }
    let a = super::conversion::si_coefficient(ctx, *left)?;
    let b = super::conversion::si_coefficient(ctx, *right)?;
    let kelvin = atoms::atom(ctx, catalogue::lookup("K")?)?;
    Ok(Value::Expr(difference_kind(
        ctx,
        ctx.multiply(ctx.add(a, b)?, kelvin)?,
    )?))
}

fn require_reading(ctx: &Ctx<'_>, value: Expr) -> Result<(), Error> {
    let scalar = ctx.integer(Integer::ONE)?;
    crate::conversion::Signature::of(ctx, value)?
        .require_compatible(&crate::conversion::Signature::of(ctx, scalar)?)
}

fn affine(ctx: &Ctx<'_>, scale: Expr) -> Result<(Expr, Expr), Error> {
    let rational = |n, d| {
        ctx.rational(Rational::new(
            Integer::from_i128(n),
            Integer::from_i128(d),
            ctx.run(),
        )?)
    };
    match unit_of(ctx, scale)?.map(|unit| unit.entry.scale) {
        Some(Scale::Offset {
            numerator,
            denominator,
            offset_numerator,
            offset_denominator,
        }) => Ok((
            rational(numerator, denominator)?,
            rational(offset_numerator, offset_denominator)?,
        )),
        _ => Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "scale".into(),
            },
            "only offset scales build temperatures this way; multiply absolute units directly, as in 300·K",
        )),
    }
}

/// A display view is not a new temperature scale for arithmetic. Its first
/// argument is the actual quantity; the second identifies the requested scale.
const DISPLAY: &str = "QuantityDisplay";

pub(crate) fn register(
    builder: &mut verin_kernel::RegistryBuilder,
) -> Result<(), verin_kernel::RegistrationError> {
    use verin_kernel::{
        Decorations, FactBits, FunctionDescriptor, FunctionProperties, PropertyValue, RuleOutcome,
    };
    let id = builder.function(FunctionDescriptor {
        name: DISPLAY.into(),
        decorations: Decorations::default(),
        arity: Some(2),
        properties: FunctionProperties::default(),
        construct: Some(|construction| {
            let ctx = construction.ctx();
            let [value, scale] = construction.arguments() else {
                unreachable!("fixed arity")
            };
            coefficient(ctx, *value, *scale)?;
            Ok(RuleOutcome::Keep)
        }),
        facts: Some(|ctx, _, args| {
            let mut facts = ctx
                .facts(args[0])
                .map(|facts| facts.into_owned())
                .unwrap_or_default();
            facts.bits.0 |= FactBits::PRESENTATION;
            facts
        }),
    })?;
    let combine = builder.property_key("combine_slotted_sum");
    builder.function_property(
        verin_kernel::BuiltinFunction::Add.id(),
        combine,
        PropertyValue::Native(temperature_sum),
    )?;
    let property = builder.property_key("unit_display_coefficient");
    builder.function_property(id, property, PropertyValue::Formula(coefficient_formula))
}

pub(crate) fn is_display(ctx: &Ctx<'_>, function: verin_kernel::FunctionId) -> bool {
    ctx.registry().function(DISPLAY) == Some(function)
}

pub(crate) fn display_parts(ctx: &Ctx<'_>, e: Expr) -> Result<Option<(Expr, Expr)>, Error> {
    if let verin_kernel::NodeView::Call {
        function,
        arguments: [value, scale],
    } = ctx.view(e)?
        && is_display(ctx, function)
    {
        return Ok(Some((*value, *scale)));
    }
    Ok(None)
}

pub(crate) fn display(ctx: &Ctx<'_>, value: Expr, scale: Expr) -> Result<Expr, Error> {
    let function = ctx
        .registry()
        .function(DISPLAY)
        .ok_or_else(atoms::not_registered)?;
    ctx.construct(function, &[ctx.force(value)?, scale])
}

fn coefficient_formula(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<Expr, Error> {
    let [value, scale] = arguments else {
        unreachable!("fixed arity")
    };
    coefficient(ctx, *value, *scale)
}

fn coefficient(ctx: &Ctx<'_>, value: Expr, scale: Expr) -> Result<Expr, Error> {
    use crate::conversion::Signature;
    let kelvin = atoms::atom(ctx, catalogue::lookup("K")?)?;
    let signature = Signature::of(ctx, value)?;
    if !super::checks::is_zero(ctx, value)? {
        signature.require_compatible(&Signature::of(ctx, kelvin)?)?;
    }
    if signature.group == super::catalogue::Group::TemperatureDifference {
        return Err(super::checks::mismatch(
            "a temperature difference is not an absolute reading; convert it to kelvin".into(),
        ));
    }
    let number = crate::conversion::si_coefficient(ctx, value)?;
    let (factor, offset) = affine(ctx, scale)?;
    ctx.add(
        ctx.multiply(
            number,
            ctx.power(factor, ctx.integer(Integer::from_i64(-1))?)?,
        )?,
        ctx.multiply(ctx.integer(Integer::from_i64(-1))?, offset)?,
    )
}
