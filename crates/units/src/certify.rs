//! The `unit_conversion` checker for `convert_units`: an independent, exact
//! confirmation that the result equals the input.
//!
//! It never builds expressions. Each side is read as a monomial: an exact
//! rational coefficient times powers of atoms (symbols, π, and other calls),
//! and every unit atom contributes its catalogue scale (with its prefix as
//! a power of ten) and the base-unit exponents of its dimension. The two
//! sides agree when the coefficients are equal and every atom's exponent
//! matches, all in exact rational arithmetic. So a wrong scale, a dropped
//! prefix, or a coefficient that does not cancel is caught, and nothing
//! relies on the construction rules that made the result. Sums are not
//! monomials; they are reported as unsupported rather than guessed.
//!
//! The result must also be in the target's units: `c * target` with only
//! coherent SI units (scale one) left in `c`, never `kilometer` for a
//! conversion to meters.

use std::collections::BTreeMap;

use cedar_kernel::{
    BuiltinFunction, Ctx, Error, EvidenceLevel, Expr, FactBits, Integer, NodeView, Rational,
    RegistrationError, RegistryBuilder, Value,
};

use crate::atoms::unit_of;
use crate::catalogue::Scale;

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.checker("convert_units", check)
}

/// A monomial: coefficient times atoms to rational powers. Unit atoms are
/// expanded into base keys `"m"`, `"kg"`, ..., `"rad"`, `"sr"`; other atoms
/// are keyed by their handle.
#[derive(Debug, PartialEq)]
struct Monomial {
    coefficient: Rational,
    powers: BTreeMap<Key, Rational>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Key {
    Base(usize),
    Pi,
    Atom(u128),
}

fn check(ctx: &Ctx<'_>, inputs: &[Value], output: &Value) -> Result<EvidenceLevel, Error> {
    let ([Value::Expr(value), Value::Expr(target)], Value::Expr(result)) = (inputs, output) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let (Some(left), Some(right)) = (monomial(ctx, *value)?, monomial(ctx, *result)?) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    if left != right {
        return Ok(EvidenceLevel::Failed);
    }
    // Equal is not enough: the claim is `c * target` with `c` free of
    // units, so `kilometer` is not `kilometer` converted to meters (R4 in
    // docs/design/checker-extraction.md). The units of `c` (the result's
    // beyond the target's) may only be coherent SI units of scale one:
    // those that turn a quantity symbol (`m` of kind mass, in SI units)
    // into a number, as in `1000*m/kg*g`.
    let (Some(wanted), Some(mut found)) = (units_in(ctx, *target)?, units_in(ctx, *result)?) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    for (key, (unit, exponent)) in wanted {
        let entry = found.entry(key).or_insert((unit, Rational::ZERO));
        entry.1 = entry.1.subtract(&exponent, ctx.run())?;
    }
    for (unit, exponent) in found.values() {
        if !exponent.is_zero() && !coherent(ctx, *unit)? {
            return Ok(EvidenceLevel::Failed);
        }
    }
    Ok(EvidenceLevel::CedarProved)
}

/// Whether `unit` is a coherent SI unit: its scale, prefix included, is
/// exactly one.
fn coherent(ctx: &Ctx<'_>, unit: Expr) -> Result<bool, Error> {
    let Some(unit) = unit_of(ctx, unit)? else {
        return Ok(false);
    };
    let Scale::Exact {
        numerator,
        denominator,
        pi: false,
    } = unit.entry.scale
    else {
        return Ok(false);
    };
    let ten = Rational::from_integer(Integer::from_i64(10));
    let scale = Rational::new(
        Integer::from_i128(numerator),
        Integer::from_i128(denominator),
        ctx.run(),
    )?
    .multiply(
        &ten.power(i64::from(unit.prefix_exponent()), ctx.run())?,
        ctx.run(),
    )?;
    Ok(scale == Rational::ONE)
}

/// The unit atoms of `e` (by content) and their exponents, when `e` is a
/// product of unit powers and factors free of units; `None` otherwise.
fn units_in(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Units>, Error> {
    let mut units = BTreeMap::new();
    if !collect_units(ctx, e, &Rational::ONE, &mut units)? {
        return Ok(None);
    }
    Ok(Some(units))
}

type Units = BTreeMap<u128, (Expr, Rational)>;

fn collect_units(
    ctx: &Ctx<'_>,
    e: Expr,
    exponent: &Rational,
    into: &mut Units,
) -> Result<bool, Error> {
    if unit_of(ctx, e)?.is_some() {
        let entry = into
            .entry(ctx.content_hash(e))
            .or_insert((e, Rational::ZERO));
        entry.1 = entry.1.add(exponent, ctx.run())?;
        return Ok(true);
    }
    match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Multiply.id() => {
            for &argument in arguments {
                if !collect_units(ctx, argument, exponent, into)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        NodeView::Call {
            function,
            arguments: [base, power],
        } if function == BuiltinFunction::Power.id() && mentions_unit(ctx, *base)? => {
            let power = match ctx.view(*power)? {
                NodeView::Integer(value) => Rational::from_integer(value.clone()),
                NodeView::Rational(value) => value.clone(),
                _ => return Ok(false),
            };
            collect_units(ctx, *base, &power.multiply(exponent, ctx.run())?, into)
        }
        // Any other part must be free of units.
        _ => Ok(!mentions_unit(ctx, e)?),
    }
}

/// Whether a unit occurs anywhere in `e`.
fn mentions_unit(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    if unit_of(ctx, e)?.is_some() {
        return Ok(true);
    }
    Ok(match ctx.view(e)? {
        NodeView::Call { arguments, .. } => {
            for &argument in arguments {
                if mentions_unit(ctx, argument)? {
                    return Ok(true);
                }
            }
            false
        }
        NodeView::Apply { head, arguments } => {
            if mentions_unit(ctx, head)? {
                return Ok(true);
            }
            for &argument in arguments {
                if mentions_unit(ctx, argument)? {
                    return Ok(true);
                }
            }
            false
        }
        NodeView::Guarded { .. } | NodeView::Pending(_) | NodeView::Lambda { .. } => true,
        _ => false,
    })
}

fn monomial(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Monomial>, Error> {
    let mut monomial = Monomial {
        coefficient: Rational::ONE,
        powers: BTreeMap::new(),
    };
    if accumulate(ctx, e, &Rational::ONE, &mut monomial)? {
        monomial.powers.retain(|_, exponent| !exponent.is_zero());
        Ok(Some(monomial))
    } else {
        Ok(None)
    }
}

/// Multiplies `into` by `e` to the power `exponent`; `false` if `e` is not
/// a monomial this checker reads.
fn accumulate(
    ctx: &Ctx<'_>,
    e: Expr,
    exponent: &Rational,
    into: &mut Monomial,
) -> Result<bool, Error> {
    if let Some(unit) = unit_of(ctx, e)? {
        let Scale::Exact {
            numerator,
            denominator,
            pi,
        } = unit.entry.scale
        else {
            return Ok(false);
        };
        let Some(power) = integer_exponent(exponent) else {
            // A fractional power of a scale need not be rational.
            return Ok(false);
        };
        let scale = Rational::new(
            Integer::from_i128(numerator),
            Integer::from_i128(denominator),
            ctx.run(),
        )?;
        let ten = Rational::from_integer(Integer::from_i64(10));
        let prefix = ten.power(i64::from(unit.prefix_exponent()), ctx.run())?;
        let factor = scale
            .multiply(&prefix, ctx.run())?
            .power(power, ctx.run())?;
        into.coefficient = into.coefficient.multiply(&factor, ctx.run())?;
        if pi {
            add_power(ctx, into, Key::Pi, exponent)?;
        }
        let entry = unit.entry;
        for base in 0..7 {
            let (numerator, denominator) = entry.dimension.exponent(base);
            if numerator != 0 {
                let own = fraction(ctx, numerator.into(), denominator.into())?;
                add_power(
                    ctx,
                    into,
                    Key::Base(base),
                    &own.multiply(exponent, ctx.run())?,
                )?;
            }
        }
        for (base, count) in [(7, entry.radians), (8, entry.steradians)] {
            if count != 0 {
                let own = fraction(ctx, count.into(), 1)?;
                add_power(
                    ctx,
                    into,
                    Key::Base(base),
                    &own.multiply(exponent, ctx.run())?,
                )?;
            }
        }
        return Ok(true);
    }
    match ctx.view(e)? {
        NodeView::Integer(value) => {
            scale_by(ctx, into, Rational::from_integer(value.clone()), exponent)
        }
        NodeView::Rational(value) => scale_by(ctx, into, value.clone(), exponent),
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Multiply.id() => {
            // `(a*b)^q = a^q * b^q` needs an integer `q` or nonnegative
            // factors (B4 in docs/design/checker-extraction.md).
            if integer_exponent(exponent).is_none() {
                for &argument in arguments {
                    if !splits_under_powers(ctx, argument)? {
                        return Ok(false);
                    }
                }
            }
            for &argument in arguments {
                if !accumulate(ctx, argument, exponent, into)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        NodeView::Call {
            function,
            arguments: [base, power],
        } if function == BuiltinFunction::Power.id() => {
            let power = match ctx.view(*power)? {
                NodeView::Integer(value) => Rational::from_integer(value.clone()),
                NodeView::Rational(value) => value.clone(),
                _ => return Ok(false),
            };
            // `(b^p)^q = b^(p*q)` needs an integer `q` or a nonnegative
            // base: `sqrt(x^2)` is `|x|`, not `x` (B4).
            if integer_exponent(exponent).is_none() && !splits_under_powers(ctx, *base)? {
                return Ok(false);
            }
            accumulate(ctx, *base, &power.multiply(exponent, ctx.run())?, into)
        }
        NodeView::Call {
            function,
            arguments: [],
        } if ctx
            .registry()
            .function_descriptor(function)
            .is_some_and(|descriptor| descriptor.name == "pi") =>
        {
            add_power(ctx, into, Key::Pi, exponent)?;
            Ok(true)
        }
        NodeView::Call { function, .. } if function == BuiltinFunction::Add.id() => Ok(false),
        NodeView::Guarded { .. } | NodeView::Pending(_) => Ok(false),
        _ => {
            add_power(ctx, into, Key::Atom(ctx.content_hash(e)), exponent)?;
            Ok(true)
        }
    }
}

/// Whether fractional powers distribute over `e`: a unit, a positive
/// number, `pi`, or a value known to be nonnegative.
fn splits_under_powers(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    if unit_of(ctx, e)?.is_some() {
        return Ok(true);
    }
    match ctx.view(e)? {
        NodeView::Integer(value) => return Ok(value.signum() >= 0),
        NodeView::Rational(value) => return Ok(value.numerator().signum() >= 0),
        _ => {}
    }
    let bits = ctx.facts(e)?.bits;
    Ok(bits.contains(FactBits::POSITIVE) || bits.contains(FactBits::NONNEGATIVE))
}

fn scale_by(
    ctx: &Ctx<'_>,
    into: &mut Monomial,
    value: Rational,
    exponent: &Rational,
) -> Result<bool, Error> {
    let Some(power) = integer_exponent(exponent) else {
        return Ok(false);
    };
    let factor = value.power(power, ctx.run())?;
    into.coefficient = into.coefficient.multiply(&factor, ctx.run())?;
    Ok(true)
}

fn integer_exponent(exponent: &Rational) -> Option<i64> {
    if exponent.is_integer() {
        exponent.numerator().to_i64()
    } else {
        None
    }
}

fn add_power(
    ctx: &Ctx<'_>,
    into: &mut Monomial,
    key: Key,
    exponent: &Rational,
) -> Result<(), Error> {
    let entry = into.powers.entry(key).or_insert(Rational::ZERO);
    *entry = entry.add(exponent, ctx.run())?;
    Ok(())
}

fn fraction(ctx: &Ctx<'_>, numerator: i64, denominator: i64) -> Result<Rational, Error> {
    Ok(Rational::new(
        Integer::from_i64(numerator),
        Integer::from_i64(denominator),
        ctx.run(),
    )?)
}
