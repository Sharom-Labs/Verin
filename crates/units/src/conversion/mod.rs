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

use cedar_kernel::{Ctx, Error, ErrorKind, Expr, Integer, NodeView, Rational};

use crate::atoms::{self, unit_of};
use crate::catalogue::{self, Scale, Unit};
use crate::dimension::BASE_NAMES;

pub(crate) use signature::Signature;

/// The coherent SI base unit of each base dimension.
const BASE_UNITS: [&str; 7] = ["m", "kg", "s", "A", "K", "mol", "cd"];

/// `value` as a coefficient times `target`, a product of units.
pub fn convert_units(ctx: &Ctx<'_>, value: Expr, target: Expr) -> Result<Expr, Error> {
    require_unit_product(ctx, target)?;
    let from = Signature::of(ctx, value)?;
    let to = Signature::of(ctx, target)?;
    from.require_convertible(&to)?;
    if value == target {
        return Ok(value);
    }
    let numerator = coherent(ctx, value)?;
    let denominator = coherent(ctx, target)?;
    let coefficient = ctx.multiply(numerator, ctx.power(denominator, minus_one(ctx)?)?)?;
    ctx.multiply(coefficient, target)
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
        } if function == cedar_kernel::BuiltinFunction::Multiply.id() => {
            let mut all = true;
            for &argument in arguments {
                all &= is_unit_product(ctx, argument)?;
            }
            all
        }
        NodeView::Call {
            function,
            arguments: [base, exponent],
        } if function == cedar_kernel::BuiltinFunction::Power.id() => {
            matches!(
                ctx.view(*exponent)?,
                NodeView::Integer(_) | NodeView::Rational(_)
            ) && is_unit_product(ctx, *base)?
        }
        _ => false,
    })
}

/// `e` with every unit atom replaced by its scale times coherent SI units.
pub(crate) fn coherent(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    if crate::checks::dimension_of(ctx, e)?.is_none() {
        return Ok(e);
    }
    if let Some(unit) = unit_of(ctx, e)? {
        return expand(ctx, unit);
    }
    match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } => {
            let arguments = arguments
                .iter()
                .map(|&argument| coherent(ctx, argument))
                .collect::<Result<Vec<_>, _>>()?;
            ctx.construct(function, &arguments)
        }
        NodeView::Guarded { value, conditions } => {
            let value = coherent(ctx, value)?;
            ctx.guarded(value, conditions)
        }
        _ => Ok(e),
    }
}

/// A unit as its exact scale times coherent base units.
fn expand(ctx: &Ctx<'_>, unit: Unit) -> Result<Expr, Error> {
    let entry = unit.entry;
    let (numerator, denominator, pi) = match entry.scale {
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
                "celsius is an offset scale: build values with celsius.at(...) or celsius.difference(...)",
            ));
        }
    };
    let mut factors = Vec::with_capacity(10);
    factors.push(scale(ctx, numerator, denominator, unit.prefix_exponent())?);
    if pi {
        let pi = ctx.registry().function("pi").ok_or_else(|| {
            Error::new(
                ErrorKind::Internal,
                "angle units need pi; register cedar-elementary-functions",
            )
        })?;
        factors.push(ctx.construct(pi, &[])?);
    }
    for (index, name) in BASE_UNITS.iter().enumerate() {
        let (numerator, denominator) = entry.dimension.exponent(index);
        if numerator != 0 {
            let base = atoms::atom(ctx, catalogue::lookup(name)?)?;
            factors.push(ctx.power(base, fraction(ctx, numerator, denominator)?)?);
        }
    }
    for (count, name) in [(entry.radians, "rad"), (entry.steradians, "sr")] {
        if count != 0 {
            let base = atoms::atom(ctx, catalogue::lookup(name)?)?;
            factors.push(ctx.power(base, fraction(ctx, count, 1)?)?);
        }
    }
    debug_assert_eq!(BASE_NAMES.len(), BASE_UNITS.len());
    let mut product = factors[0];
    for &factor in &factors[1..] {
        product = ctx.multiply(product, factor)?;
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
