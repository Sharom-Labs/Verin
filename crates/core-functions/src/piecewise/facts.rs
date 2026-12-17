//! Facts of a piecewise value: what every branch value has. Its value at
//! any point where it is defined is one of them.

use cedar_kernel::{Ctx, Expr, FactBits, Facts, FunctionId, StandardDomain};

/// Facts about the value; the kernel adds the markers its parts contain.
const PROPERTY_BITS: u32 = FactBits::POSITIVE
    | FactBits::NEGATIVE
    | FactBits::ZERO
    | FactBits::NONZERO
    | FactBits::NONNEGATIVE
    | FactBits::NONPOSITIVE
    | FactBits::SCALAR;

pub fn compute(ctx: &Ctx<'_>, _function: FunctionId, arguments: &[Expr]) -> Facts {
    let mut values = arguments.iter().step_by(2);
    let Some(&first) = values.next() else {
        return Facts::default();
    };
    let Ok(first) = ctx.facts(first) else {
        return Facts::default();
    };
    let mut facts = first.into_owned();
    facts.bits.0 &= PROPERTY_BITS;
    for &value in values {
        let Ok(other) = ctx.facts(value) else {
            return Facts::default();
        };
        facts.bits.0 &= other.bits.0;
        facts.domain.standard = StandardDomain(facts.domain.standard.0 & other.domain.standard.0);
        if facts.domain.shape != other.domain.shape {
            facts.domain.shape = None;
        }
        if facts.domain.custom != other.domain.custom {
            facts.domain.custom = None;
        }
        facts.slots.retain(|slot| other.slots.contains(slot));
    }
    facts
}
