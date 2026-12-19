use verin_arithmetic::{Ball, Dyadic, Rational, Rounding};
use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};
use verin_kernel::{Ctx, Error, Expr};

use crate::{precision, value};

type Endpoints = (Rational, Rational);

pub(crate) enum Bounds {
    Real(Endpoints),
    Complex(Box<[Endpoints; 2]>),
}

pub(crate) fn bound_prepared(
    ctx: &Ctx<'_>,
    source: Expr,
    precision: precision::Precision,
) -> Result<Bounds, Error> {
    let component = |part| match part {
        RealComponent::Exact(value) => Ok(Some((value.clone(), value))),
        RealComponent::Enclosed(ball) => {
            let (lo, hi) = endpoints(&ball)?;
            let enough = match precision.digits {
                Some(digits) => {
                    precision::decimal(ctx, &lo, digits)? == precision::decimal(ctx, &hi, digits)?
                }
                None => same_rounding(ctx, &lo, &hi, precision.bits, Rounding::Nearest)?.is_some(),
            };
            Ok::<_, Error>(enough.then_some((lo, hi)))
        }
    };
    refine_prepared(ctx, source, precision.bits, |result| match result {
        ClosedEvaluation::Real(part) => Ok(component(part)?.map(Bounds::Real)),
        ClosedEvaluation::Complex(parts) => {
            let [real, imaginary] = *parts;
            let (Some(real), Some(imaginary)) = (component(real)?, component(imaginary)?) else {
                return Ok(None);
            };
            Ok(Some(Bounds::Complex(Box::new([real, imaginary]))))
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
                let (lo, hi) = endpoints(&ball)?;
                same_rounding(ctx, &lo, &hi, bits, rounding)?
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

pub(crate) fn numeric_source(ctx: &Ctx<'_>, source: Expr) -> Result<Expr, Error> {
    if let Some(integral) = verin_integration::pending_integral(ctx, source)? {
        return Ok(integral);
    }
    if let Some(sum) = verin_calculus::pending_sum(ctx, source)? {
        return Ok(sum);
    }
    let source = ctx.force_tree(source)?;
    if verin_rewriting::binder::names(ctx, source)?.is_some() {
        Ok(source)
    } else {
        ctx.force(source)
    }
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
    let sum = verin_calculus::numeric_sum(ctx, source)?;
    let integral = verin_integration::numeric_path(ctx, source)?;
    let mut work = (target + 16).min(precision::MAXIMUM);
    loop {
        ctx.check()?;
        let result = match &sum {
            Some(sum) => crate::summation::enclose(ctx, sum, work)?,
            None => {
                if let Some(path) = &integral {
                    use verin_checking::checkers::{integrate_improper_real, integrate_real};
                    let ball = match (&path.lower, &path.upper) {
                        (Some(a), Some(b)) => integrate_real(ctx, path.body, a, b, work)?,
                        (a, b) => {
                            integrate_improper_real(ctx, path.body, a.as_ref(), b.as_ref(), work)?
                        }
                    };
                    let Some(ball) = ball else {
                        return Err(precision::not_reached(
                            "certified quadrature could not enclose this integral",
                        ));
                    };
                    ClosedEvaluation::Real(RealComponent::Enclosed(if path.reversed {
                        ball.negate()
                    } else {
                        ball
                    }))
                } else {
                    evaluate_closed(ctx, source, work)?
                }
            }
        };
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
        work = (work * 2).min(precision::MAXIMUM);
    }
}
