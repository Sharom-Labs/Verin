//! The sampling loop shared by every exact checker.

use std::collections::HashMap;

use cedar_arithmetic::Integer;
use cedar_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, EvidenceLevel, Expr, SymbolId};

use super::evaluate::Evaluator;
use super::gaussian::Gaussian;
use super::points::{Sampler, symbols};

/// Stop after this many points agree.
const ENOUGH_POINTS: usize = 8;
/// Fewer agreeing points than this is inconclusive.
const MINIMUM_POINTS: usize = 4;
/// Give up after this many attempts (points outside the domain or not
/// exactly evaluable are skipped).
const ATTEMPTS: usize = 48;

/// What a property says at one point.
pub(crate) enum Verdict {
    Holds,
    Fails,
    /// The point says nothing: outside the domain, or not exact.
    Skip,
}

/// The result of checking a property at sample points.
pub(crate) enum Outcome {
    Level(EvidenceLevel),
    /// The property fails at this point.
    Refuted(HashMap<SymbolId, Gaussian>),
}

/// Tests `property` at deterministic sample points for the symbols of
/// `roots`. With no symbols at all, one exact evaluation decides the claim
/// for every value: `CedarProved`. Otherwise agreeing exact points give
/// `NumericallyChecked` (exact arithmetic, but only at samples).
pub(crate) fn check_at_points(
    ctx: &Ctx<'_>,
    roots: &[Expr],
    mut property: impl FnMut(&mut Evaluator<'_, '_>) -> Result<Verdict, Error>,
) -> Result<Outcome, Error> {
    let symbols = symbols(ctx, roots)?;
    let seed = roots
        .iter()
        .fold(0u128, |seed, &e| seed.rotate_left(7) ^ ctx.content_hash(e));
    let mut sampler = Sampler::new(seed);
    let mut agreed = 0;
    let attempts = if symbols.is_empty() { 1 } else { ATTEMPTS };
    for _ in 0..attempts {
        let Some(point) = sampler.point(ctx, &symbols)? else {
            continue;
        };
        let mut evaluator = Evaluator::new(ctx, &point);
        match property(&mut evaluator)? {
            Verdict::Holds => agreed += 1,
            Verdict::Fails => return Ok(Outcome::Refuted(point)),
            Verdict::Skip => {}
        }
        if agreed >= ENOUGH_POINTS {
            break;
        }
    }
    Ok(Outcome::Level(if symbols.is_empty() && agreed == 1 {
        EvidenceLevel::CedarProved
    } else if agreed >= MINIMUM_POINTS {
        EvidenceLevel::NumericallyChecked
    } else {
        EvidenceLevel::Inconclusive
    }))
}

/// `ClaimRefuted` for `claim`, with the point as `x = value` conditions.
pub(crate) fn refuted(
    ctx: &Ctx<'_>,
    claim: Expr,
    point: &HashMap<SymbolId, Gaussian>,
    roots: &[Expr],
    what: &str,
) -> Result<Error, Error> {
    let mut equations = Vec::new();
    for (id, symbol) in symbols(ctx, roots)? {
        if let Some(value) = point.get(&id) {
            let value = expression(ctx, value)?;
            equations.push(ctx.construct_builtin(BuiltinFunction::Equal, &[symbol, value])?);
        }
    }
    let counterexample = ctx.construct_builtin(BuiltinFunction::And, &equations)?;
    Ok(Error::new(
        ErrorKind::ClaimRefuted {
            claim,
            counterexample: Some(counterexample),
        },
        format!("internal error: the checker refuted {what}; please report this bug"),
    ))
}

/// `a + b i` as an expression, with `i` written `(-1)^(1/2)`.
fn expression(ctx: &Ctx<'_>, value: &Gaussian) -> Result<Expr, Error> {
    let leaf = |value: &cedar_arithmetic::Rational| {
        if value.is_integer() {
            ctx.integer(value.numerator().clone())
        } else {
            ctx.rational(value.clone())
        }
    };
    let real = leaf(&value.real)?;
    if value.is_real() {
        return Ok(real);
    }
    let half = cedar_arithmetic::Rational::new(Integer::ONE, Integer::from_i64(2), ctx.run())?;
    let unit = ctx.power(ctx.integer(Integer::from_i64(-1))?, ctx.rational(half)?)?;
    let imaginary = ctx.multiply(leaf(&value.imaginary)?, unit)?;
    ctx.add(real, imaginary)
}
