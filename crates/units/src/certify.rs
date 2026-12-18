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
    let ([Value::Expr(value), Value::Expr(_)], Value::Expr(result)) = (inputs, output) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let (Some(left), Some(right)) = (monomial(ctx, *value)?, monomial(ctx, *result)?) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    Ok(if left == right {
        EvidenceLevel::CedarProved
    } else {
        EvidenceLevel::Failed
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
