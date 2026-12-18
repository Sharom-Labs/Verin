//! `.convert_units(target)`: a quantity as an exact coefficient times a
//! target unit product, within SI.
//!
//! Both sides are written in coherent SI units (every unit atom replaced by
//! its exact scale times the base units of its dimension; radians and
//! steradians stay, so angles keep their kind), and the coefficient is
//! their quotient, so `(36·km/(3600·s)).convert_units(m/s)` is `10·m/s`.
//! The base units cancel by the ordinary power rules, and every scale is an
//! exact rational (times π for angles): the coefficient is exact.

mod signature;

use verin_kernel::{Ctx, Error, ErrorKind, Expr, Integer, NodeView, Rational};

use crate::atoms::{self, unit_of};
use crate::catalogue::{self, Group, Scale, Unit};
use crate::dimension::BASE_NAMES;

pub(crate) use signature::Signature;

/// The coherent SI base unit of each base dimension.
const BASE_UNITS: [&str; 7] = ["m", "kg", "s", "A", "K", "mol", "cd"];

/// `value` as a coefficient times `target`, a product of units.
pub fn convert_units(ctx: &Ctx<'_>, value: Expr, target: Expr) -> Result<Expr, Error> {
    if unit_of(ctx, target)?.is_some_and(|unit| matches!(unit.entry.scale, Scale::Offset { .. })) {
        return crate::offset::display(ctx, value, target);
    }
    let value = ctx.force(value)?;
    require_unit_product(ctx, target)?;
    let from = Signature::of(ctx, value)?;
    let to = Signature::of(ctx, target)?;
    if crate::checks::is_zero(ctx, value)? {
        return Ok(value);
    }
    from.require_compatible(&to)?;
    if value == target {
        return Ok(value);
    }
    let numerator = si_coefficient(ctx, value)?;
    let denominator = si_coefficient(ctx, target)?;
    let coefficient = ctx.multiply(numerator, ctx.power(denominator, minus_one(ctx)?)?)?;
    let result = ctx.multiply(coefficient, target)?;
    preserve_kind(ctx, result, from, to)
}

/// Module preferences are display choices within the same SI dimension
/// system. An unlisted kind keeps its preferred coherent SI unit.
pub(crate) fn to_system(ctx: &Ctx<'_>, value: Expr, system: &str) -> Result<Expr, Error> {
    let preferred: &[&str] = match system {
        "si" => return to_si(ctx, value),
        "imperial" => &["imperial.yard", "imperial.pound", "imperial.gallon"],
        "us_customary" => &[
            "imperial.yard",
            "imperial.pound",
            "us_customary.gallon",
            "us_customary.fahrenheit",
        ],
        "astronomical" => &[
            "astronomical.parsec",
            "astronomical.julian_year",
            "astronomical.jansky",
        ],
        "cgs" => &["cgs.dyne", "cgs.erg", "cgs.gal", "cgs.poise", "cgs.stokes"],
        _ => {
            return Err(Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "target".into(),
                },
                format!("unknown unit system '{system}'"),
            ));
        }
    };
    let value = ctx.force(value)?;
    let signature = Signature::of(ctx, value)?;
    for name in preferred {
        let unit = catalogue::lookup(name)?;
        let entry = unit.entry;
        if entry.dimension == signature.dimension
            && i64::from(entry.radians) * 12 == signature.radians
            && i64::from(entry.steradians) * 12 == signature.steradians
            && entry.group == signature.group
        {
            return convert_units(ctx, value, atoms::atom(ctx, unit)?);
        }
    }
    to_si(ctx, value)
}

/// Convert to the preferred coherent unit without dropping an explicit kind.
pub(crate) fn to_si(ctx: &Ctx<'_>, value: Expr) -> Result<Expr, Error> {
    let value = ctx.force(value)?;
    let signature = Signature::of(ctx, value)?;
    for entry in &catalogue::ENTRIES {
        if entry.dimension == signature.dimension
            && i64::from(entry.radians) * 12 == signature.radians
            && i64::from(entry.steradians) * 12 == signature.steradians
            && entry.group == signature.group
            && matches!(
                entry.scale,
                Scale::Exact {
                    numerator: 1,
                    denominator: 1,
                    pi: 0
                }
            )
        {
            return convert_units(
                ctx,
                value,
                atoms::atom(ctx, catalogue::lookup(entry.name)?)?,
            );
        }
    }
    if signature.group == Group::Torque {
        let newton = atoms::atom(ctx, catalogue::lookup("N")?)?;
        let metre = atoms::atom(ctx, catalogue::lookup("m")?)?;
        return convert_units(ctx, value, ctx.multiply(newton, metre)?);
    }
    let target = coherent_axes(
        ctx,
        signature.dimension,
        signature.radians,
        signature.steradians,
    )?;
    if !is_unit_product(ctx, target)? {
        return si_coefficient(ctx, value); // dimensionless without angles
    }
    convert_units(ctx, value, target)
}

fn preserve_kind(
    ctx: &Ctx<'_>,
    value: Expr,
    from: Signature,
    target: Signature,
) -> Result<Expr, Error> {
    let wanted = if target.group == Group::Plain {
        from
    } else {
        target
    };
    if wanted.group != Group::Plain
        && let Some(kind) = crate::kinds::KINDS
            .iter()
            .find(|kind| Signature::of_kind(kind) == wanted)
    {
        return crate::tag::with_kind(ctx, value, kind);
    }
    Ok(value)
}

fn minus_one(ctx: &Ctx<'_>) -> Result<Expr, Error> {
    ctx.integer(Integer::from_i64(-1))
}

/// A target must be units only: a unit, a product of units, or a unit to a
/// rational power (`m/s²`).
fn require_unit_product(ctx: &Ctx<'_>, target: Expr) -> Result<(), Error> {
    if is_unit_product(ctx, target)? {
        return Ok(());
    }
    Err(Error::new(
        ErrorKind::InvalidArgument {
            parameter: "target".into(),
        },
        "the target must be a unit or a product of units, such as m/s or kg·m²",
    ))
}

fn is_unit_product(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    if let Some(unit) = unit_of(ctx, e)? {
        return Ok(matches!(unit.entry.scale, Scale::Exact { .. }));
    }
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == verin_kernel::BuiltinFunction::Multiply.id() => {
            let mut all = true;
            for &argument in arguments {
                all &= is_unit_product(ctx, argument)?;
            }
            all
        }
        NodeView::Call {
            function,
            arguments: [base, exponent],
        } if function == verin_kernel::BuiltinFunction::Power.id() => {
            matches!(
                ctx.view(*exponent)?,
                NodeView::Integer(_) | NodeView::Rational(_)
            ) && is_unit_product(ctx, *base)?
        }
        _ => false,
    })
}

/// The scalar reading in coherent SI axes. Extract the scale through sums,
/// products and powers so their unit factors cannot be left in the reading.
pub(crate) fn si_coefficient(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    if crate::checks::dimension_of(ctx, e)?.is_none() {
        return Ok(e);
    }
    if let Some((value, _)) = crate::tag::read(ctx, e)? {
        return si_coefficient(ctx, value);
    }
    if let Some((value, _)) = crate::offset::display_parts(ctx, e)? {
        return si_coefficient(ctx, value);
    }
    if let Some(unit) = unit_of(ctx, e)? {
        return unit_scale(ctx, unit);
    }
    use verin_kernel::BuiltinFunction as B;
    match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if [B::Add, B::Multiply, B::Power, B::Magnitude, B::Hold]
            .iter()
            .any(|b| b.id() == function) =>
        {
            let arguments = arguments
                .iter()
                .map(|&argument| si_coefficient(ctx, argument))
                .collect::<Result<Vec<_>, _>>()?;
            ctx.construct(function, &arguments)
        }
        NodeView::Guarded { value, conditions } => {
            ctx.guarded(si_coefficient(ctx, value)?, conditions)
        }
        _ => {
            let signature = Signature::of(ctx, e)?;
            let axes = coherent_axes(
                ctx,
                signature.dimension,
                signature.radians,
                signature.steradians,
            )?;
            ctx.multiply(e, ctx.power(axes, minus_one(ctx)?)?)
        }
    }
}

fn unit_scale(ctx: &Ctx<'_>, unit: Unit) -> Result<Expr, Error> {
    let (numerator, denominator, pi) = match unit.entry.scale {
        Scale::Exact {
            numerator,
            denominator,
            pi,
        } => (numerator, denominator, pi),
        Scale::Measured => {
            return Err(Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "value".into(),
                },
                format!(
                    "{} has a measured SI scale, not an exact one, so it does not convert exactly",
                    unit.name()
                ),
            ));
        }
        Scale::Offset { .. } => {
            return Err(Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "value".into(),
                },
                "build offset readings with .at(...) or .difference(...), as in celsius.at(20)",
            ));
        }
    };
    let scale = scale(ctx, numerator, denominator, unit.prefix_exponent())?;
    if pi != 0 {
        let power = pi;
        let pi = ctx.registry().function("pi").ok_or_else(|| {
            Error::new(
                ErrorKind::Internal,
                "angle units need pi; register verin-elementary-functions",
            )
        })?;
        return ctx.multiply(
            scale,
            ctx.power(
                ctx.construct(pi, &[])?,
                ctx.integer(Integer::from_i64(i64::from(power)))?,
            )?,
        );
    }
    Ok(scale)
}

pub(crate) fn coherent_axes(
    ctx: &Ctx<'_>,
    dimension: crate::Dimension,
    radians: i64,
    steradians: i64,
) -> Result<Expr, Error> {
    debug_assert_eq!(BASE_NAMES.len(), BASE_UNITS.len());
    let mut product = ctx.integer(Integer::ONE)?;
    let physical = BASE_UNITS.iter().enumerate().map(|(index, name)| {
        let (numerator, denominator) = dimension.exponent(index);
        (*name, numerator, denominator)
    });
    let angles = [("rad", radians as i32, 12), ("sr", steradians as i32, 12)];
    for (name, numerator, denominator) in physical.chain(angles) {
        if numerator != 0 {
            let base = atoms::atom(ctx, catalogue::lookup(name)?)?;
            product = ctx.multiply(
                product,
                ctx.power(base, fraction(ctx, numerator, denominator)?)?,
            )?;
        }
    }
    Ok(product)
}

fn fraction(ctx: &Ctx<'_>, numerator: i32, denominator: i32) -> Result<Expr, Error> {
    let value = Rational::new(
        Integer::from_i64(numerator.into()),
        Integer::from_i64(denominator.into()),
        ctx.run(),
    )?;
    ctx.rational(value)
}

/// `numerator / denominator · 10^exponent`, exactly.
fn scale(ctx: &Ctx<'_>, numerator: i128, denominator: i128, exponent: i32) -> Result<Expr, Error> {
    let ten = Rational::from_integer(Integer::from_i64(10));
    let power = ten.power(i64::from(exponent), ctx.run())?;
    let base = Rational::new(
        Integer::from_i128(numerator),
        Integer::from_i128(denominator),
        ctx.run(),
    )?;
    ctx.rational(base.multiply(&power, ctx.run())?)
}
