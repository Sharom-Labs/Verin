//! Facts of kept calls of the complex-component functions: sufficient
//! conditions that hold wherever the call is defined; missing evidence
//! means no claim.
//!
//! | Call | Facts |
//! |---|---|
//! | `abs z` | real, nonnegative (`absNonnegativeFact`); positive if `z` is nonzero (`absNonzero`) |
//! | `conjugate z` | complex; nonzero if `z` is (`conjugateNonzero`) |
//! | `real_part z`, `imaginary_part z`, `phase z` | real (`realPartIsReal`, `imaginaryPartIsReal`, `phaseIsReal`) |
//! | `sign z` | for real `z`: an integer with `z`'s sign (`signRealInteger`, `signRealSign`); nonzero if `z` is (`signNonzero`) |

use cedar_kernel::{Ctx, Expr, FactBits, Facts, FunctionId, StandardDomain};

use super::{Component, part_of};
use crate::facts::{eligible, nonzero, real};

const MARKERS: u32 = FactBits::HAS_HOLD
    | FactBits::HAS_PATTERN_VARIABLE
    | FactBits::HAS_PENDING
    | FactBits::HAS_INFINITY;
const REAL: u16 = StandardDomain::REALS | StandardDomain::COMPLEXES;
const INTEGER: u16 = StandardDomain::INTEGERS | StandardDomain::RATIONALS | REAL;
const POSITIVE: u32 = FactBits::POSITIVE | FactBits::NONZERO | FactBits::NONNEGATIVE;
const SIGNS: u32 = FactBits::POSITIVE
    | FactBits::NEGATIVE
    | FactBits::ZERO
    | FactBits::NONZERO
    | FactBits::NONNEGATIVE
    | FactBits::NONPOSITIVE;

fn with_bits(domain: u16, bits: u32) -> Facts {
    let mut facts = Facts::default();
    facts.domain.standard = StandardDomain(domain | StandardDomain::COMPLEXES);
    facts.bits = FactBits(FactBits::SCALAR | bits);
    facts
}

pub(crate) fn compute(ctx: &Ctx<'_>, function: FunctionId, arguments: &[Expr]) -> Facts {
    let ([argument], Some(part)) = (arguments, part_of(ctx, function)) else {
        return Facts::default();
    };
    let Ok(source) = ctx.facts(*argument) else {
        return Facts::default();
    };
    let markers = source.bits.0 & MARKERS;
    let mut unmarked = source.into_owned();
    unmarked.bits.0 &= !MARKERS;
    if !eligible(&unmarked) {
        return Facts {
            bits: FactBits(markers),
            ..Facts::default()
        };
    }
    let is_nonzero = nonzero(unmarked.bits);
    let mut facts = match part {
        Component::Magnitude if is_nonzero => with_bits(REAL, POSITIVE),
        Component::Magnitude => with_bits(REAL, FactBits::NONNEGATIVE),
        Component::Conjugate if is_nonzero => with_bits(0, FactBits::NONZERO),
        Component::Conjugate => with_bits(0, 0),
        Component::RealPart | Component::ImaginaryPart | Component::Phase => with_bits(REAL, 0),
        Component::Sign if real(&unmarked) => with_bits(INTEGER, unmarked.bits.0 & SIGNS),
        Component::Sign if is_nonzero => with_bits(0, FactBits::NONZERO),
        Component::Sign => with_bits(0, 0),
    };
    facts.bits.0 |= markers;
    facts
}
