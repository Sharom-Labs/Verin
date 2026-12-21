//! Facts of a root node: real (with its sign) or not, nonzero, scalar.

use verin_kernel::{Ctx, Error, Expr, FactBits, Facts, FunctionId, StandardDomain};

use crate::{cache, function::read_arguments};

pub(crate) fn facts(ctx: &Ctx<'_>, _: FunctionId, arguments: &[Expr]) -> Facts {
    // Without the location (isolation stopped at a limit), the root of a
    // polynomial with rational coefficients is still a finite complex number.
    infer(ctx, arguments).unwrap_or_else(|_| {
        let mut facts = Facts::default();
        facts.domain.standard =
            StandardDomain(StandardDomain::COMPLEXES | StandardDomain::EXTENDED_COMPLEXES);
        facts.bits = FactBits(FactBits::SCALAR);
        facts
    })
}

fn infer(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<Facts, Error> {
    let mut facts = Facts::default();
    let mut bits = FactBits::SCALAR | FactBits::NONZERO;
    let mut standard = StandardDomain::COMPLEXES | StandardDomain::EXTENDED_COMPLEXES;
    let (polynomial, index) = read_arguments(ctx, arguments)?;
    let interval = cache::with_real(ctx, &polynomial, |real| real.get(index).cloned())?;
    if let Some(interval) = interval {
        standard |= StandardDomain::REALS | StandardDomain::EXTENDED_REALS;
        // A kept root has degree at least 3 and is irreducible: never 0.
        if interval.lower.signum() >= 0 {
            bits |= FactBits::POSITIVE | FactBits::NONNEGATIVE;
        } else if interval.upper.signum() <= 0 {
            bits |= FactBits::NEGATIVE | FactBits::NONPOSITIVE;
        }
    }
    facts.domain.standard = StandardDomain(standard);
    facts.bits = FactBits(bits);
    Ok(facts)
}
