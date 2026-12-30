//! `arcsin`, `arccos`, `arctan`, `arsinh`, `arcosh`, and `artanh`: exact
//! values at the special points, parity, and the poles of `arctan` and
//! `artanh`; `arctan_xy` in [`arctan_xy`]. Principal branches (Kahan's
//! formulas): see lean/Verin/Rules/InverseTrigonometric.lean and
//! Hyperbolic.lean.

mod arctan_xy;
mod table;

use verin_arithmetic::Integer;
use verin_kernel::{BuiltinFunction, Construction, Ctx, Error, Expr, FactBits, RuleOutcome, Value};

pub(crate) use arctan_xy::construct as construct_arctan_xy;

use crate::constants::{is_imaginary_unit, pi};
use crate::facts::{eligible, number};
use crate::guards::undefined;
use crate::names::Named;
use crate::parity::{negate, negative};
use crate::special::{Special, special};

pub(crate) fn construct(
    construction: &mut Construction<'_, '_>,
    named: Named,
) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let [argument] = construction.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let argument = *argument;
    let facts = ctx.facts(argument)?;
    if !eligible(&facts) {
        if facts.bits.contains(verin_kernel::FactBits::HAS_INFINITY) {
            return crate::infinite::at_infinity(
                construction,
                crate::infinite::Function::Named(named),
                argument,
            );
        }
        return Ok(RuleOutcome::Keep);
    }
    if facts.bits.contains(FactBits::ZERO) {
        return Ok(table::value(construction, named, Special::Zero, false)?
            .map_or(RuleOutcome::Keep, RuleOutcome::Replace));
    }
    reject_pole(ctx, named, argument)?;
    if let Some(value) = special(ctx, argument)? {
        return Ok(table::value(construction, named, value, false)?
            .map_or(RuleOutcome::Keep, RuleOutcome::Replace));
    }
    if !negative(ctx, argument)? {
        return Ok(RuleOutcome::Keep);
    }
    let positive = negate(ctx, argument)?;
    match named {
        Named::Arcsin | Named::Arctan | Named::Arsinh | Named::Artanh => {
            construction.cite(match named {
                Named::Arcsin => "Verin.Rules.arcsinNegate",
                Named::Arctan => "Verin.Rules.arctanNegate",
                Named::Arsinh => "Verin.Rules.arsinhNegate",
                _ => "Verin.Rules.artanhNegate",
            });
            Ok(RuleOutcome::Replace(negate(
                ctx,
                named.call(ctx, &[positive])?,
            )?))
        }
        Named::Arccos | Named::Arcosh => {
            if let Some(value) = special(ctx, positive)? {
                return Ok(table::value(construction, named, value, true)?
                    .map_or(RuleOutcome::Keep, RuleOutcome::Replace));
            }
            // arccos(-x) = π - arccos(x) for negative numbers only: a
            // symbolic `arccos(-x)` stays.
            if named == Named::Arccos && number(ctx, argument)?.is_some() {
                construction.cite("Verin.Rules.arccosNegate");
                let reflected = negate(ctx, named.call(ctx, &[positive])?)?;
                return Ok(RuleOutcome::Replace(ctx.add(pi(ctx)?, reflected)?));
            }
            Ok(RuleOutcome::Keep)
        }
        _ => Ok(RuleOutcome::Keep),
    }
}

/// `arctan(±i)` and `artanh(±1)` raise `Undefined`: the logarithmic
/// singularities (Verin.Rules.rejectArctanImaginaryUnit,
/// Verin.Rules.rejectArtanhOne).
fn reject_pole(ctx: &Ctx<'_>, named: Named, argument: Expr) -> Result<(), Error> {
    match named {
        Named::Arctan if plus_or_minus(ctx, argument, is_imaginary_unit)? => Err(undefined(
            None,
            "arctan is undefined at ±i (its logarithmic singularities)",
        )),
        Named::Artanh if plus_or_minus(ctx, argument, is_one)? => Err(undefined(
            None,
            "artanh is undefined at ±1 (its logarithmic singularities)",
        )),
        _ => Ok(()),
    }
}

fn is_one(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(number(ctx, e)?
        .is_some_and(|value| value.numerator().to_i64() == Some(1) && value.is_integer()))
}

/// Whether `e` or `-e` satisfies `test`.
fn plus_or_minus(
    ctx: &Ctx<'_>,
    e: Expr,
    test: fn(&Ctx<'_>, Expr) -> Result<bool, Error>,
) -> Result<bool, Error> {
    if test(ctx, e)? {
        return Ok(true);
    }
    if !negative(ctx, e)? {
        return Ok(false);
    }
    test(ctx, negate(ctx, e)?)
}

/// `1 + z²` (`sign` 1) or `1 - z²` (`sign` -1).
pub(crate) fn one_plus_square(ctx: &Ctx<'_>, z: Expr, sign: i64) -> Result<Expr, Error> {
    let square = ctx.power(z, ctx.integer(Integer::from_i64(2))?)?;
    let term = ctx.multiply(ctx.integer(Integer::from_i64(sign))?, square)?;
    ctx.construct_builtin(BuiltinFunction::Add, &[ctx.integer(Integer::ONE)?, term])
}

/// The [`DEFINED_WHERE_NONZERO`](verin_core_functions::DEFINED_WHERE_NONZERO)
/// hook of `arctan` (`sign` 1) and `artanh` (-1).
pub(crate) fn one_plus_square_of(
    ctx: &Ctx<'_>,
    arguments: &[Value],
    sign: i64,
) -> Result<Value, Error> {
    let &[Value::Expr(z)] = arguments else {
        return Ok(Value::Nothing);
    };
    one_plus_square(ctx, z, sign).map(Value::Expr)
}
