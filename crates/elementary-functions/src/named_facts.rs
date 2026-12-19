//! Facts of kept calls of the inverse trigonometric and hyperbolic
//! functions: sufficient conditions that hold wherever the call is defined
//! (missing evidence means no claim). Ranges such as `-π/2 ≤ arcsin x ≤
//! π/2` are not expressible; realness and sign are.

use std::cmp::Ordering;

use verin_arithmetic::{Integer, Rational};
use verin_kernel::{Ctx, Error, Expr, FactBits, Facts, StandardDomain};

use crate::facts::{MARKERS, eligible, number, real, with_bits};
use crate::names::Named;

const POSITIVE: u32 = FactBits::POSITIVE | FactBits::NONZERO | FactBits::NONNEGATIVE;
const NEGATIVE: u32 = FactBits::NEGATIVE | FactBits::NONZERO | FactBits::NONPOSITIVE;

pub(crate) fn compute(ctx: &Ctx<'_>, named: Named, arguments: &[Expr]) -> Facts {
    infer(ctx, named, arguments).unwrap_or_default()
}

fn infer(ctx: &Ctx<'_>, named: Named, arguments: &[Expr]) -> Result<Facts, Error> {
    let mut markers = 0;
    let mut sources = Vec::with_capacity(arguments.len());
    for &argument in arguments {
        let mut facts = ctx.facts(argument)?.into_owned();
        markers |= facts.bits.0 & MARKERS;
        facts.bits.0 &= !MARKERS;
        if !eligible(&facts) {
            return Ok(Facts {
                bits: FactBits(markers),
                ..Facts::default()
            });
        }
        sources.push(facts);
    }
    let mut facts = match (named, sources.as_slice(), arguments) {
        (Named::ArctanXY, [_, y], _) => real_with(sign(y)),
        (_, [source], [argument]) => one_argument(ctx, named, source, *argument)?,
        _ => return Ok(Facts::default()),
    };
    facts.bits.0 |= markers;
    Ok(facts)
}

fn real_with(bits: u32) -> Facts {
    with_bits(StandardDomain::REALS, bits)
}

/// The sign bits of a real argument's facts.
fn sign(facts: &Facts) -> u32 {
    if !real(facts) {
        0
    } else if facts.bits.contains(FactBits::POSITIVE) {
        POSITIVE
    } else if facts.bits.contains(FactBits::NEGATIVE) {
        NEGATIVE
    } else {
        0
    }
}

fn rational(numerator: i64) -> Rational {
    Rational::from_integer(Integer::from_i64(numerator))
}

fn one_argument(
    ctx: &Ctx<'_>,
    named: Named,
    source: &Facts,
    argument: Expr,
) -> Result<Facts, Error> {
    let complex = with_bits(0, 0);
    let is_real = real(source);
    Ok(match named {
        // Verin.Rules.arctanReal, arctanPositive, arctanNegative;
        // sinhReal, sinhPositive, sinhNegative; tanhReal, tanhPositive,
        // tanhNegative; arsinhReal, arsinhPositive, arsinhNegative.
        Named::Arctan | Named::Sinh | Named::Tanh | Named::Arsinh if is_real => {
            real_with(sign(source))
        }
        // Verin.Rules.coshPositive.
        Named::Cosh if is_real => real_with(POSITIVE),
        Named::Arcsin | Named::Arccos | Named::Arcosh | Named::Artanh => {
            match number(ctx, argument)? {
                Some(value) => exact(named, &value),
                None => complex,
            }
        }
        _ => complex,
    })
}

/// At an exact rational: real inside the interval where the function is
/// real, with its sign.
fn exact(named: Named, value: &Rational) -> Facts {
    let against = |bound: i64| value.cmp(&rational(bound));
    let closed = against(-1) != Ordering::Less && against(1) != Ordering::Greater;
    let open = against(-1) == Ordering::Greater && against(1) == Ordering::Less;
    let signed = match value.signum() {
        1 => POSITIVE,
        -1 => NEGATIVE,
        _ => 0,
    };
    match named {
        // Verin.Rules.arcsinPositive, arcsinNegative.
        Named::Arcsin if closed => real_with(signed),
        // Verin.Rules.arccosNonnegative, arccosPositive.
        Named::Arccos if closed => real_with(if against(1) == Ordering::Less {
            POSITIVE
        } else {
            FactBits::NONNEGATIVE
        }),
        // Verin.Rules.artanhPositive, artanhNegative (open interval).
        Named::Artanh if open => real_with(signed),
        // Verin.Rules.arcoshNonnegative, arcoshPositive.
        Named::Arcosh => match against(1) {
            Ordering::Greater => real_with(POSITIVE),
            Ordering::Equal => real_with(FactBits::NONNEGATIVE),
            Ordering::Less => with_bits(0, 0),
        },
        _ => with_bits(0, 0),
    }
}
