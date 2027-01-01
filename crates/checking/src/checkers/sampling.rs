//! The sampling loop shared by every exact checker.

use verin_arithmetic::Integer;
use verin_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, EvidenceLevel, Expr, IdMap, SymbolId};

use super::closed::{self, Request};
use super::evaluate::{Evaluation, Evaluator, Samples};
use super::gaussian::Gaussian;
use super::points::{Sampler, symbols, symbols_and_functions, with_interval_ends};
use super::poles::points_at_poles;
use verin_kernel::Truth;

/// Stop after this many points agree.
const ENOUGH_POINTS: usize = 8;
/// Fewer agreeing points than this is inconclusive.
const MINIMUM_POINTS: usize = 4;
/// Give up after this many attempts (points outside the domain or not
/// evaluable are skipped).
const ATTEMPTS: usize = 48;
/// Box precisions, in bits: the first, then twice raised when boxes are too
/// wide to decide.
const PRECISIONS: [u64; 3] = [64, 128, 256];

/// What a property says at one point.
pub(crate) enum Verdict {
    /// Holds exactly.
    Holds,
    /// Consistent with holding: the boxes of the two sides overlap and are
    /// narrow. Never more than numerical evidence.
    HoldsApproximately,
    /// Fails for certain: unequal exact values or disjoint boxes.
    Fails,
    /// The boxes are too wide to decide; more precision may.
    Undecided,
    /// The point says nothing: outside the domain, or not evaluable.
    Skip,
}

/// The result of checking a property at sample points.
pub(crate) enum Outcome {
    Level(EvidenceLevel),
    /// The property fails at this point.
    Refuted(IdMap<SymbolId, Gaussian>),
}

/// Tests `property` at deterministic sample points for the symbols of
/// `roots`. With no symbols at all, one exact evaluation decides the claim
/// for every value: `VerinProved`; one agreement of boxes is only
/// `NumericallyChecked`. Otherwise agreeing points (exact or boxes) give
/// `NumericallyChecked`: only at samples. Points are evaluated exactly
/// first; those that need boxes are evaluated afterwards (only while too few
/// points agree), at the first box precision and again at higher ones while
/// undecided.
pub(crate) fn check_at_points(
    ctx: &Ctx<'_>,
    roots: &[Expr],
    property: impl FnMut(&mut Evaluator<'_, '_>) -> Result<Verdict, Error>,
) -> Result<Outcome, Error> {
    sample(ctx, roots, None, property)
}

/// Closed scalar claims take their exact verdict only from the extracted
/// property. Sampling remains useful for refutations and numerical evidence.
pub(super) fn check_property(
    ctx: &Ctx<'_>,
    roots: &[Expr],
    request: Request<'_>,
) -> Result<Outcome, Error> {
    sample(ctx, roots, Some(&request), |ev| match request {
        Request::Equation(guards, given, left, right) => {
            let mut holds = ev.all(guards)?;
            if let (Truth::True, Some(c)) = (holds, given) {
                holds = ev.truth(c)?;
            }
            super::equation_at_point(ev, holds, left, right)
        }
        Request::Assume(condition, left, right) => {
            let holds = ev.truth(condition)?;
            if holds == Truth::False {
                return Ok(match ev.value(right)? {
                    value if value.is_value() => Verdict::Fails,
                    Evaluation::Undecided => Verdict::Undecided,
                    _ => Verdict::Skip,
                });
            }
            super::equation_at_point(ev, holds, left, right)
        }
        Request::Step(conditions, step) => {
            if ev.all(conditions)? != Truth::True {
                return Ok(Verdict::Skip);
            }
            let expected = ev.call(step.function, &step.arguments)?;
            super::agrees(ev, &expected, step.output)
        }
        Request::Value(x, e) => super::agrees(ev, &Evaluation::Value(x.clone()), e),
    })
}

fn sample(
    ctx: &Ctx<'_>,
    roots: &[Expr],
    request: Option<&Request<'_>>,
    mut property: impl FnMut(&mut Evaluator<'_, '_>) -> Result<Verdict, Error>,
) -> Result<Outcome, Error> {
    let (symbols, functions) = symbols_and_functions(ctx, roots)?;
    let closed = symbols.is_empty() && !functions;
    if closed
        && let Some(request) = request
        && closed::proves(ctx, request)?
    {
        return Ok(Outcome::Level(EvidenceLevel::VerinProved));
    }
    let seed = roots
        .iter()
        .fold(0u128, |seed, &e| seed.rotate_left(7) ^ ctx.content_hash(e));
    let symbols = with_interval_ends(ctx, symbols)?;
    let mut sampler = Sampler::new(seed);
    let mut agreed = 0;
    let closed_exact = closed && request.is_none();
    // Points exact evaluation could not decide but boxes may, for the
    // second pass: exact points are cheaper, so they come first.
    let mut deferred = Vec::new();
    // A claim of equal values that the first point does not refute is also
    // tried at its poles, which refute it or say nothing.
    let mut aimed = request.is_some();
    let mut samples = Samples::default();
    let attempts = if symbols.is_empty() { 1 } else { ATTEMPTS };
    for _ in 0..attempts {
        let Some(point) = sampler.point(ctx, &symbols)? else {
            continue;
        };
        let mut evaluator = Evaluator::new(ctx, &point, None, seed);
        evaluator.closed_exact = closed_exact;
        evaluator.samples = std::mem::take(&mut samples);
        let verdict = property(&mut evaluator)?;
        samples = std::mem::take(&mut evaluator.samples);
        if !matches!(verdict, Verdict::Fails) && std::mem::take(&mut aimed) {
            for pole in points_at_poles(ctx, roots, &symbols, &point, seed)? {
                let mut evaluator = Evaluator::new(ctx, &pole, None, seed);
                evaluator.samples = std::mem::take(&mut samples);
                if matches!(property(&mut evaluator)?, Verdict::Fails) {
                    return Ok(Outcome::Refuted(pole));
                }
                samples = evaluator.samples;
            }
        }
        match verdict {
            Verdict::Holds => {
                agreed += 1;
                if closed_exact {
                    return Ok(Outcome::Level(EvidenceLevel::VerinProved));
                }
            }
            Verdict::Fails => return Ok(Outcome::Refuted(point)),
            _ if evaluator.needed_boxes() => deferred.push(point),
            _ => {}
        }
        if agreed >= ENOUGH_POINTS {
            break;
        }
    }
    for point in deferred {
        if agreed >= ENOUGH_POINTS {
            break;
        }
        for precision in PRECISIONS {
            let mut evaluator = Evaluator::new(ctx, &point, Some(precision), seed);
            evaluator.samples = std::mem::take(&mut samples);
            let verdict = property(&mut evaluator)?;
            samples = evaluator.samples;
            match verdict {
                // Even an exact-looking value may depend on a box-decided branch.
                Verdict::Holds | Verdict::HoldsApproximately => agreed += 1,
                Verdict::Fails => return Ok(Outcome::Refuted(point)),
                Verdict::Undecided => continue,
                Verdict::Skip => {}
            }
            break;
        }
    }
    Ok(Outcome::Level(
        if agreed >= MINIMUM_POINTS || (symbols.is_empty() && agreed == 1) {
            EvidenceLevel::NumericallyChecked
        } else {
            EvidenceLevel::Inconclusive
        },
    ))
}

/// Points tried by [`at_some_point`].
const SOME_POINT_ATTEMPTS: usize = 8;

/// Whether `property` holds at some sample point for the symbols of
/// `roots`, evaluated with boxes at the middle precision. A witness, so
/// `property` must only hold for certain (an exact value, or a box that
/// decides it); `false` means "not found", never "fails everywhere".
pub(crate) fn at_some_point(
    ctx: &Ctx<'_>,
    roots: &[Expr],
    mut property: impl FnMut(&mut Evaluator<'_, '_>) -> Result<bool, Error>,
) -> Result<bool, Error> {
    let symbols = with_interval_ends(ctx, symbols(ctx, roots)?)?;
    let seed = roots
        .iter()
        .fold(0u128, |seed, &e| seed.rotate_left(7) ^ ctx.content_hash(e));
    let mut sampler = Sampler::new(seed);
    let attempts = if symbols.is_empty() {
        1
    } else {
        SOME_POINT_ATTEMPTS
    };
    for _ in 0..attempts {
        let Some(point) = sampler.point(ctx, &symbols)? else {
            continue;
        };
        let mut evaluator = Evaluator::new(ctx, &point, Some(PRECISIONS[1]), seed);
        if property(&mut evaluator)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `ClaimRefuted` for `claim`, with the point as `x = value` conditions.
pub(crate) fn refuted(
    ctx: &Ctx<'_>,
    claim: Expr,
    point: &IdMap<SymbolId, Gaussian>,
    roots: &[Expr],
    what: &str,
) -> Result<Error, Error> {
    let mut equations = Vec::new();
    for (id, symbol) in with_interval_ends(ctx, symbols(ctx, roots)?)? {
        if let Some(value) = point.get(&id) {
            let value = expression(ctx, value)?;
            equations.push(ctx.claim_call(BuiltinFunction::Equal, &[symbol, value])?);
        }
    }
    let counterexample = ctx.claim_call(BuiltinFunction::And, &equations)?;
    Ok(Error::new(
        ErrorKind::ClaimRefuted {
            claim,
            counterexample: Some(counterexample),
        },
        format!("internal error: the checker refuted {what}; please report this bug"),
    ))
}

/// `a + b i` as an expression, with `i` written `(-1)^(1/2)`.
pub(super) fn expression(ctx: &Ctx<'_>, value: &Gaussian) -> Result<Expr, Error> {
    let leaf = |value: &verin_arithmetic::Rational| {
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
    let half = verin_arithmetic::Rational::new(Integer::ONE, Integer::from_i64(2), ctx.run())?;
    let unit = ctx.power(ctx.integer(Integer::from_i64(-1))?, ctx.rational(half)?)?;
    let imaginary = ctx.multiply(leaf(&value.imaginary)?, unit)?;
    ctx.add(real, imaginary)
}
