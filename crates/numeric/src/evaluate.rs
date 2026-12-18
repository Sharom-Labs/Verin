use verin_arithmetic::{Ball, Dyadic, Rational, Rounding};
use verin_checking::checkers::{RealEvaluation, evaluate_real};
use verin_kernel::{Ctx, Error, Expr};

use crate::{precision, value};

pub(crate) fn bound(
    ctx: &Ctx<'_>,
    source: Expr,
    precision: precision::Precision,
) -> Result<(Rational, Rational), Error> {
    refine(ctx, source, precision.bits, |result| match result {
        RealEvaluation::Exact(value) => Ok(Some((value.clone(), value))),
        RealEvaluation::Enclosed(ball) => {
            let (lo, hi) = endpoints(&ball)?;
            let enough = match precision.digits {
                Some(digits) => {
                    precision::decimal(ctx, &lo, digits)? == precision::decimal(ctx, &hi, digits)?
                }
                None => same_rounding(ctx, &lo, &hi, precision.bits, Rounding::Nearest)?.is_some(),
            };
            Ok(enough.then_some((lo, hi)))
        }
        _ => Ok(None),
    })
}

pub(crate) fn rounded(ctx: &Ctx<'_>, source: Expr, bits: u64) -> Result<Expr, Error> {
    let rounding = value::rounding(ctx);
    refine(ctx, source, bits, |result| {
        let rounded = match result {
            RealEvaluation::Exact(value) => {
                Some(Dyadic::from_rational(&value, bits, rounding, ctx.run())?.0)
            }
            RealEvaluation::Enclosed(ball) => {
                let (lo, hi) = endpoints(&ball)?;
                same_rounding(ctx, &lo, &hi, bits, rounding)?
            }
            _ => None,
        };
        rounded
            .map(|dyadic| value::float(ctx, &dyadic, bits))
            .transpose()
    })
}

fn same_rounding(
    ctx: &Ctx<'_>,
    lo: &Rational,
    hi: &Rational,
    bits: u64,
    rounding: Rounding,
) -> Result<Option<Dyadic>, Error> {
    let lower = Dyadic::from_rational(lo, bits, rounding, ctx.run())?.0;
    let upper = Dyadic::from_rational(hi, bits, rounding, ctx.run())?.0;
    Ok((lower == upper).then_some(lower))
}

fn endpoints(ball: &Ball) -> Result<(Rational, Rational), Error> {
    value::check_rational_size(ball.midpoint())?;
    value::check_rational_size(ball.radius())?;
    Ok(ball.enclosure())
}

fn refine<T>(
    ctx: &Ctx<'_>,
    source: Expr,
    target: u64,
    test: impl Fn(RealEvaluation) -> Result<Option<T>, Error>,
) -> Result<T, Error> {
    let mut source = ctx.force(source)?;
    while let Some((original, _)) = value::read_approximation(ctx, source)? {
        ctx.check()?;
        source = ctx.force(original)?;
    }
    if let Some(float) = value::read_float(ctx, source)? {
        value::check_rational_size(&float)?;
        if let Some(answer) = test(RealEvaluation::Exact(float.to_rational()))? {
            return Ok(answer);
        }
    }
    let mut work = (target + 16).min(precision::MAXIMUM);
    loop {
        ctx.check()?;
        let result = evaluate_real(ctx, source, work)?;
        if matches!(result, RealEvaluation::Unsupported) {
            return Err(precision::not_reached(
                "no guaranteed real evaluation is available for this expression",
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
        work = (work * 2).min(precision::MAXIMUM);
    }
}
