use verin_arithmetic::{Ball, Dyadic, Integer, Rational, Rounding};
use verin_checking::checkers::{ClosedEvaluation, ClosedRefinement, RealComponent};
use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeKind, NodeView};

use crate::{precision, value};

type Endpoints = (Rational, Rational);

pub(crate) enum Bounds {
    Compact(i64),
    Real(Endpoints),
    Complex([Endpoints; 2]),
}

pub(crate) fn bound_prepared(
    ctx: &Ctx<'_>,
    source: Expr,
    precision: precision::Precision,
    compact: bool,
) -> Result<Bounds, Error> {
    let component = |part| match part {
        RealComponent::Exact(value) => Ok(Some((value.clone(), value))),
        RealComponent::Enclosed(ball) => {
            if precision.decimal.is_none()
                && let Some(ends) = WordEndpoints::of(&ball)
            {
                return Ok(ends
                    .agree(precision.bits, Rounding::Nearest)
                    .is_some()
                    .then(|| {
                        (
                            word_dyadic(ends.lo.into(), ends.exponent).to_rational(),
                            word_dyadic(ends.hi.into(), ends.exponent).to_rational(),
                        )
                    }));
            }
            let (lo, hi) = dyadic_ends(&ball)?;
            let enough = match &precision.decimal {
                Some(decimal) => decimal.agree(ctx, &ball, &lo, &hi)?,
                None => agree_binary(&lo, &hi, precision.bits, Rounding::Nearest)?.is_some(),
            };
            Ok::<_, Error>(enough.then(|| (lo.to_rational(), hi.to_rational())))
        }
    };
    refine_prepared(ctx, source, precision.bits, |result| match result {
        ClosedEvaluation::Real(RealComponent::Enclosed(ref ball))
            if compact
                && precision.decimal.is_none()
                && let Some(word) = crate::compact_enclosure::encode(ball, precision.bits) =>
        {
            Ok(Some(Bounds::Compact(word)))
        }
        ClosedEvaluation::Real(part) => Ok(component(part)?.map(Bounds::Real)),
        ClosedEvaluation::Complex(parts) => {
            let [real, imaginary] = parts;
            let (Some(real), Some(imaginary)) = (component(real)?, component(imaginary)?) else {
                return Ok(None);
            };
            Ok(Some(Bounds::Complex([real, imaginary])))
        }
        _ => Ok(None),
    })
}

pub(crate) fn rounded(ctx: &Ctx<'_>, source: Expr, bits: u64) -> Result<Expr, Error> {
    let rounding = value::rounding(ctx);
    refine(ctx, source, bits, |result| {
        let rounded = match result {
            ClosedEvaluation::Real(RealComponent::Exact(value)) => {
                Some(Dyadic::from_rational(&value, bits, rounding, ctx.run())?.0)
            }
            ClosedEvaluation::Real(RealComponent::Enclosed(ball)) => {
                if let Some(ends) = WordEndpoints::of(&ball) {
                    ends.agree(bits, rounding)
                        .map(|word| word_dyadic(word, ends.exponent))
                } else {
                    let (lo, hi) = dyadic_ends(&ball)?;
                    agree_binary(&lo, &hi, bits, rounding)?
                }
            }
            ClosedEvaluation::Complex(_) => {
                return Err(precision::not_reached("Float needs a real value"));
            }
            _ => None,
        };
        rounded
            .map(|dyadic| value::float(ctx, &dyadic, bits))
            .transpose()
    })
}

/// Exact endpoints on one grid, when both fit in signed words. A wider
/// alignment or an exponent outside this small window uses generic dyadics.
struct WordEndpoints {
    lo: i64,
    hi: i64,
    exponent: i64,
}

impl WordEndpoints {
    fn of(ball: &Ball) -> Option<Self> {
        let (mid, rad) = (ball.midpoint(), ball.radius());
        let exponent = mid.exponent().min(rad.exponent());
        // Also keep this path inside the rational endpoint allocation limit.
        if !(-1024..=1024).contains(&exponent) {
            return None;
        }
        let align = |value: &Dyadic| {
            let shift = value.exponent().checked_sub(exponent)?;
            if shift >= 63 {
                return None;
            }
            Some(i128::from(value.mantissa().to_i64()?) << shift)
        };
        let (m, r) = (align(mid)?, align(rad)?);
        Some(Self {
            lo: (m - r).try_into().ok()?,
            hi: (m + r).try_into().ok()?,
            exponent,
        })
    }

    fn agree(&self, bits: u64, rounding: Rounding) -> Option<i128> {
        let lo = round_word(self.lo, bits, rounding);
        let hi = round_word(self.hi, bits, rounding);
        (lo == hi).then_some(lo)
    }
}

/// Return the rounded value in units of the *original* grid. This also
/// compares endpoints across a power of two without assuming that they
/// discard the same number of bits.
fn round_word(word: i64, bits: u64, rounding: Rounding) -> i128 {
    let magnitude = word.unsigned_abs();
    let drop = u64::from(u64::BITS - magnitude.leading_zeros()).saturating_sub(bits);
    if drop == 0 {
        return word.into();
    }
    let mask = (1 << drop) - 1;
    let rest = magnitude & mask;
    let truncated = magnitude & !mask;
    let half = 1 << (drop - 1);
    let up = match rounding {
        Rounding::Nearest => rest > half || (rest == half && (truncated >> drop) & 1 != 0),
        Rounding::TowardZero => false,
        Rounding::TowardPositiveInfinity => word > 0 && rest != 0,
        Rounding::TowardNegativeInfinity => word < 0 && rest != 0,
    };
    let rounded = i128::from(truncated) + (i128::from(up) << drop);
    if word < 0 { -rounded } else { rounded }
}

fn word_dyadic(word: i128, exponent: i64) -> Dyadic {
    let zeros = word.trailing_zeros().min(127);
    Dyadic::from_parts(
        Integer::from_i128(word >> zeros),
        exponent + i64::from(zeros),
    )
    .expect("short endpoints are far from the exponent limit")
}

fn agree_binary(
    lo: &Dyadic,
    hi: &Dyadic,
    bits: u64,
    rounding: Rounding,
) -> Result<Option<Dyadic>, Error> {
    let lower = lo.round(bits, rounding)?.0;
    let upper = hi.round(bits, rounding)?.0;
    Ok((lower == upper).then_some(lower))
}

fn dyadic_ends(ball: &Ball) -> Result<(Dyadic, Dyadic), Error> {
    value::check_rational_size(ball.midpoint())?;
    value::check_rational_size(ball.radius())?;
    Ok((
        ball.midpoint().subtract(ball.radius())?,
        ball.midpoint().add(ball.radius())?,
    ))
}

pub(crate) fn numeric_source(ctx: &Ctx<'_>, source: Expr) -> Result<Expr, Error> {
    // Only pending calls can have an alternate source captured by a solver.
    if ctx.node_kind(source)? == NodeKind::Pending {
        if let Some(integral) = verin_integration::pending_integral(ctx, source)? {
            return Ok(integral);
        }
        if let Some(sum) = verin_calculus::pending_sum(ctx, source)? {
            return Ok(sum);
        }
    }
    ctx.force_tree(source)
}

pub(crate) fn refine<T>(
    ctx: &Ctx<'_>,
    source: Expr,
    target: u64,
    test: impl Fn(ClosedEvaluation) -> Result<Option<T>, Error>,
) -> Result<T, Error> {
    refine_prepared(ctx, numeric_source(ctx, source)?, target, test)
}

fn refine_prepared<T>(
    ctx: &Ctx<'_>,
    mut source: Expr,
    target: u64,
    test: impl Fn(ClosedEvaluation) -> Result<Option<T>, Error>,
) -> Result<T, Error> {
    while let Some((original, _)) = value::read_approximation(ctx, source)? {
        ctx.check()?;
        source = numeric_source(ctx, original)?;
    }
    if let Some(float) = value::read_float(ctx, source)? {
        value::check_rational_size(&float)?;
        if let Some(answer) = test(ClosedEvaluation::Real(RealComponent::Exact(
            float.to_rational(),
        )))? {
            return Ok(answer);
        }
    }
    // A bound sum or integral has at least a body and a domain, even
    // when wrapped in a binder's presentation node. Do not start either
    // domain recognizer for a literal, scalar arithmetic, or a unary call.
    if let NodeView::Call {
        function,
        arguments: [_, _, ..],
    } = ctx.view(source)?
        && function != B::Add.id()
        && function != B::Multiply.id()
        && function != B::Power.id()
        && let Some(result) = refine_binder(ctx, source, target, &test)?
    {
        return Ok(result);
    }
    let closed = ClosedRefinement::new(ctx, source);
    refine_with(ctx, target, |bits| closed.evaluate(bits), test)
}

// Keep the quadrature and sum setup out of the ordinary closed-expression
// path. Both use the same precision schedule and acceptance checks.
#[inline(never)]
fn refine_binder<T>(
    ctx: &Ctx<'_>,
    source: Expr,
    target: u64,
    test: impl Fn(ClosedEvaluation) -> Result<Option<T>, Error>,
) -> Result<Option<T>, Error> {
    if let Some(sum) = verin_calculus::numeric_sum(ctx, source)? {
        return refine_with(
            ctx,
            target,
            |bits| crate::summation::enclose(ctx, &sum, bits),
            test,
        )
        .map(Some);
    }
    let Some(path) = verin_integration::numeric_path(ctx, source)? else {
        return Ok(None);
    };
    use verin_checking::checkers::{integrate_improper_real, integrate_real};
    let enclose = |bits| {
        let ball = match (&path.lower, &path.upper) {
            (Some(a), Some(b)) => integrate_real(ctx, path.body, a, b, bits)?,
            (a, b) => integrate_improper_real(ctx, path.body, a.as_ref(), b.as_ref(), bits)?,
        };
        let Some(ball) = ball else {
            return Err(precision::not_reached(
                "certified quadrature could not enclose this integral",
            ));
        };
        Ok(ClosedEvaluation::Real(RealComponent::Enclosed(
            if path.reversed { ball.negate() } else { ball },
        )))
    };
    refine_with(ctx, target, enclose, test).map(Some)
}

fn refine_with<T>(
    ctx: &Ctx<'_>,
    target: u64,
    evaluate: impl Fn(u64) -> Result<ClosedEvaluation, Error>,
    test: impl Fn(ClosedEvaluation) -> Result<Option<T>, Error>,
) -> Result<T, Error> {
    let mut work = (target + 8).min(precision::MAXIMUM);
    loop {
        ctx.check()?;
        let result = evaluate(work)?;
        if matches!(result, ClosedEvaluation::Unsupported) {
            return Err(precision::not_reached(
                "no guaranteed evaluation is available for this expression",
            ));
        }
        if let Some(answer) = test(result)? {
            return Ok(answer);
        }
        if work == precision::MAXIMUM {
            return Err(precision::not_reached(
                "could not establish the requested precision from the enclosure",
            ));
        }
        work = if work == target + 8 {
            (target + 16).min(precision::MAXIMUM)
        } else {
            (work * 2).min(precision::MAXIMUM)
        };
    }
}
