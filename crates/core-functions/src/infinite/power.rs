//! Powers with an infinite base or exponent.
//!
//! | Power | Result | Lean |
//! |---|---|---|
//! | `v^0`, `v` infinite | `1` (the empty product, as for every base) | `infinityPowerZero`, `negativeInfinityPowerZero` |
//! | `∞^a`, `a` a positive real | `∞` | `infinityPower`, `infinityRealPowerPositive` |
//! | `(-∞)^n`, `n` a positive integer | `∞` for even `n`, `-∞` for odd | `negativeInfinityEvenPower`, `negativeInfinityOddPower` |
//! | `complex_infinity^n`, `n` a positive integer | `complex_infinity` | `complexInfinityRealPowerPositive` |
//! | `v^a`, `v` infinite, `a` a negative real | `0` (`1/∞ = 0`) | `infinityRealPowerNegative`, `negativeInfinityRealPowerNegative`, `complexInfinityRealPowerNegative` |
//! | `r^∞`, `r^-∞` for an exact `r > 0`, `r ≠ 1` | `∞` or `0` by `r` against 1 | `powerInfinityAboveOne`, `powerInfinityBelowOne`, `powerNegativeInfinityAboveOne`, `powerNegativeInfinityBelowOne` |
//! | `0^∞` | `0` | `zeroPowerInfinity` |
//! | `1^±∞`, `0^-∞` | `Undefined` | `MustFail.oneToInfinity` |
//! | `∞^∞`, `∞^-∞` | `∞`, `0` | `infinityPowerInfinity`, `infinityPowerNegativeInfinity` |
//! | anything else (`(-∞)^(1/2)`, `x^∞`, `(-2)^∞`) | kept | — |

use super::{Infinite, infinite, undefined, value};
use crate::{facts, guards};
use verin_arithmetic::Integer;
use verin_kernel::{Construction, Error, Expr, FactBits, NodeView, RuleOutcome};

pub fn power(
    construction: &mut Construction<'_, '_>,
    base: Expr,
    exponent: Expr,
) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    match (infinite(ctx, base)?, infinite(ctx, exponent)?) {
        (Some(atom), None) => infinite_base(construction, atom, base, exponent),
        (None, Some(atom)) => infinite_exponent(construction, base, atom),
        (Some(Infinite::Positive), Some(Infinite::Positive)) => {
            construction.cite("Verin.Rules.infinityPowerInfinity");
            Ok(RuleOutcome::Replace(base))
        }
        (Some(Infinite::Positive), Some(Infinite::Negative)) => {
            construction.cite("Verin.Rules.infinityPowerNegativeInfinity");
            Ok(RuleOutcome::Replace(ctx.integer(Integer::ZERO)?))
        }
        _ => Ok(RuleOutcome::Keep),
    }
}

fn infinite_base(
    construction: &mut Construction<'_, '_>,
    atom: Infinite,
    base: Expr,
    exponent: Expr,
) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let index = ctx.facts(exponent)?;
    if !facts::eligible(&index) {
        return Ok(RuleOutcome::Keep);
    }
    if let NodeView::Integer(n) = ctx.view(exponent)? {
        if n.is_zero() {
            construction.cite(match atom {
                Infinite::Negative => "Verin.Rules.negativeInfinityPowerZero",
                _ => "Verin.Rules.infinityPowerZero",
            });
            return Ok(RuleOutcome::Replace(ctx.integer(Integer::ONE)?));
        }
        if *n == Integer::ONE {
            construction.cite("Verin.Rules.exponentOne");
            return Ok(RuleOutcome::Replace(base));
        }
        if atom == Infinite::Negative && n.signum() > 0 {
            let even = crate::exact::even(ctx, n)?;
            construction.cite(if even {
                "Verin.Rules.negativeInfinityEvenPower"
            } else {
                "Verin.Rules.negativeInfinityOddPower"
            });
            let result = if even {
                Infinite::Positive
            } else {
                Infinite::Negative
            };
            return Ok(RuleOutcome::Replace(value(ctx, result)?));
        }
    }
    if !facts::real(&index) {
        return Ok(RuleOutcome::Keep);
    }
    let positive = index.bits.contains(FactBits::POSITIVE);
    let negative = index.bits.contains(FactBits::NEGATIVE);
    // `complex_infinity` to a positive power is proved for integers only.
    let integer = matches!(ctx.view(exponent)?, NodeView::Integer(_));
    let raises = match atom {
        Infinite::Positive => positive,
        Infinite::Negative => false,
        Infinite::Complex => positive && integer,
    };
    if !(negative || raises) {
        return Ok(RuleOutcome::Keep);
    }
    if !guards::preserve(construction, &[exponent])? {
        return Ok(RuleOutcome::Keep);
    }
    if negative {
        construction.cite(match atom {
            Infinite::Positive => "Verin.Rules.infinityRealPowerNegative",
            Infinite::Negative => "Verin.Rules.negativeInfinityRealPowerNegative",
            Infinite::Complex => "Verin.Rules.complexInfinityRealPowerNegative",
        });
        return Ok(RuleOutcome::Replace(ctx.integer(Integer::ZERO)?));
    }
    construction.cite(match atom {
        Infinite::Complex => "Verin.Rules.complexInfinityRealPowerPositive",
        _ if integer => "Verin.Rules.infinityPower",
        _ => "Verin.Rules.infinityRealPowerPositive",
    });
    Ok(RuleOutcome::Replace(base))
}

fn infinite_exponent(
    construction: &mut Construction<'_, '_>,
    base: Expr,
    atom: Infinite,
) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let Some(r) = crate::exact::number(ctx, base)? else {
        return Ok(RuleOutcome::Keep);
    };
    if atom == Infinite::Complex || r.signum() < 0 {
        return Ok(RuleOutcome::Keep);
    }
    let upward = atom == Infinite::Positive;
    if r.numerator().is_zero() {
        if !upward {
            return Err(undefined("0 to the power -infinity is undefined"));
        }
        construction.cite("Verin.Rules.zeroPowerInfinity");
        return Ok(RuleOutcome::Replace(base));
    }
    let one = crate::exact::integer(1);
    if r == one {
        return Err(undefined("1 to an infinite power is undefined"));
    }
    let above = r > one;
    construction.cite(match (upward, above) {
        (true, true) => "Verin.Rules.powerInfinityAboveOne",
        (true, false) => "Verin.Rules.powerInfinityBelowOne",
        (false, true) => "Verin.Rules.powerNegativeInfinityAboveOne",
        (false, false) => "Verin.Rules.powerNegativeInfinityBelowOne",
    });
    Ok(RuleOutcome::Replace(if upward == above {
        value(ctx, Infinite::Positive)?
    } else {
        ctx.integer(Integer::ZERO)?
    }))
}
