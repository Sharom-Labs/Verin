use crate::exact;
use verin_kernel::{
    BuiltinFunction, Ctx, Error, Expr, FactBits, Facts, FunctionId, StandardDomain,
};

const COMPLEX: u16 = StandardDomain::COMPLEXES;
const REAL: u16 = COMPLEX | StandardDomain::REALS;
const RATIONAL: u16 = REAL | StandardDomain::RATIONALS;
const INTEGER: u16 = RATIONAL | StandardDomain::INTEGERS;
const NATURAL: u16 = INTEGER | StandardDomain::NATURALS;
/// Values the finite-scalar rules leave alone: an infinity among them
/// sends a rule to its cold path (see `infinite`).
const MARKERS: u32 = FactBits::HAS_HOLD
    | FactBits::HAS_PATTERN_VARIABLE
    | FactBits::HAS_PENDING
    | FactBits::HAS_INFINITY;

#[inline]
pub fn nonzero(bits: FactBits) -> bool {
    bits.contains(FactBits::NONZERO | FactBits::POSITIVE | FactBits::NEGATIVE)
}
#[inline]
pub fn nonnegative(bits: FactBits) -> bool {
    bits.contains(FactBits::NONNEGATIVE | FactBits::POSITIVE | FactBits::ZERO)
}
#[inline]
pub fn nonpositive(bits: FactBits) -> bool {
    bits.contains(FactBits::NONPOSITIVE | FactBits::NEGATIVE | FactBits::ZERO)
}

#[inline]
fn domain(facts: &Facts) -> u16 {
    let standard = facts.domain.standard;
    if facts.domain.shape.is_some() || !facts.bits.contains(FactBits::SCALAR) {
        return 0;
    }
    if standard.contains(StandardDomain::NATURALS) {
        NATURAL
    } else if standard.contains(StandardDomain::INTEGERS) {
        INTEGER
    } else if standard.contains(StandardDomain::RATIONALS) {
        RATIONAL
    } else if standard.contains(StandardDomain::REALS) {
        REAL
    } else if standard.contains(StandardDomain::COMPLEXES) {
        COMPLEX
    } else {
        0
    }
}

#[inline]
pub fn real(facts: &Facts) -> bool {
    domain(facts) & StandardDomain::REALS != 0
}
#[inline]
pub fn integral(facts: &Facts) -> bool {
    domain(facts) & StandardDomain::INTEGERS != 0
}

/// A finite complex scalar ([`Facts::is_finite_scalar`]) without markers:
/// the values the finite-scalar rules handle.
#[inline]
pub fn eligible(facts: &Facts) -> bool {
    facts.is_finite_scalar() && !facts.bits.contains(MARKERS)
}

fn signed(zero: bool, nonnull: bool, above: bool, below: bool) -> u32 {
    if zero || (above && below) {
        return FactBits::ZERO | FactBits::NONNEGATIVE | FactBits::NONPOSITIVE;
    }
    let mut bits = if nonnull { FactBits::NONZERO } else { 0 };
    if above {
        bits |= FactBits::NONNEGATIVE;
        if nonnull {
            bits |= FactBits::POSITIVE
        }
    }
    if below {
        bits |= FactBits::NONPOSITIVE;
        if nonnull {
            bits |= FactBits::NEGATIVE
        }
    }
    bits
}

pub fn compute(ctx: &Ctx<'_>, function: FunctionId, arguments: &[Expr]) -> Facts {
    infer(ctx, function, arguments).unwrap_or(Facts {
        bits: FactBits(FactBits::HAS_PARTIAL),
        ..Facts::default()
    })
}

fn infer(ctx: &Ctx<'_>, function: FunctionId, arguments: &[Expr]) -> Result<Facts, Error> {
    let mut result = Facts::default();
    let mut common = NATURAL;
    let mut above = true;
    let mut below = function != BuiltinFunction::Multiply.id();
    let mut all_nonzero = true;
    let mut any_nonzero = false;
    let mut zero = false;
    for &argument in arguments {
        let facts = ctx.facts(argument)?;
        common &= domain(&facts);
        let bits = facts.bits;
        result.bits.0 |= bits.0 & MARKERS;
        zero |= bits.contains(FactBits::ZERO);
        all_nonzero &= nonzero(bits);
        any_nonzero |= nonzero(bits);
        if function == BuiltinFunction::Multiply.id() {
            if nonpositive(bits) {
                std::mem::swap(&mut above, &mut below)
            } else if !nonnegative(bits) {
                above = false;
                below = false
            }
        } else {
            above &= nonnegative(bits);
            below &= nonpositive(bits)
        }
    }
    if common == 0 {
        if function == BuiltinFunction::Power.id() {
            result.bits.0 |= FactBits::HAS_PARTIAL;
        }
        return Ok(result);
    }
    let (mut standard, sign) = if function == BuiltinFunction::Power.id() {
        power(ctx, arguments[0], arguments[1])?
    } else if function == BuiltinFunction::Multiply.id() {
        (common, signed(zero, all_nonzero, above, below))
    } else {
        (
            common,
            signed(false, any_nonzero && (above || below), above, below),
        )
    };
    result.bits.0 |= FactBits::SCALAR | sign;
    if result.bits.contains(FactBits::ZERO) {
        standard = NATURAL
    }
    if standard & StandardDomain::INTEGERS != 0 && nonnegative(result.bits) {
        standard = NATURAL
    }
    result.domain.standard = StandardDomain(standard);
    Ok(result)
}

fn power(ctx: &Ctx<'_>, base: Expr, exponent: Expr) -> Result<(u16, u32), Error> {
    let source = ctx.facts(base)?;
    let index = ctx.facts(exponent)?;
    let positive = index.bits.contains(FactBits::POSITIVE);
    let zero = source.bits.contains(FactBits::ZERO) && positive;
    let nonnull = nonzero(source.bits) || index.bits.contains(FactBits::NEGATIVE);
    let mut standard = COMPLEX;
    let mut above = nonnegative(source.bits) && real(&index);
    let mut below = false;
    if integral(&index) {
        standard = domain(&source)
            & if nonnegative(index.bits) {
                NATURAL
            } else {
                RATIONAL
            };
        if real(&source)
            && let Some(value) = exact::number(ctx, exponent)?
        {
            if exact::even(ctx, value.numerator())? {
                above = true
            } else {
                below = nonpositive(source.bits)
            }
        }
    } else if above {
        standard = REAL
    }
    let mut bits = signed(zero, nonnull, above, below);
    if !nonnegative(index.bits) && !nonzero(source.bits) {
        // x⁻¹ is undefined at 0, as is x^a unless a is nonnegative.
        bits |= FactBits::HAS_PARTIAL;
    }
    Ok((standard, bits))
}
