use verin_arithmetic::{Ball, Dyadic, Rational, Rounding};
use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};
use verin_kernel::{Ctx, Error, Expr};

use crate::{precision, value};

type Endpoints = (Rational, Rational);

pub(crate) enum Bounds {
    Real(Endpoints),
    Complex(Box<[Endpoints; 2]>),
}

pub(crate) fn bound(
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
    refine(ctx, source, precision.bits, |result| match result {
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

fn enclose_path(
    ctx: &Ctx<'_>,
    path: &verin_integration::NumericPath,
    bits: u64,
    rational_panels: &mut Option<Option<Vec<Expr>>>,
) -> Result<Option<Ball>, Error> {
    use verin_arithmetic::Integer;
    use verin_checking::checkers::{integrate_improper_real, integrate_real};
    let (a, b) = (path.lower.as_ref(), path.upper.as_ref());
    if let (Some(a), Some(b)) = (a, b) {
        return integrate_real(ctx, path.body, a, b, bits);
    }
    if let Some(ball) = integrate_improper_real(ctx, path.body, a, b, bits)? {
        return Ok(Some(ball));
    }
    let panels = match rational_panels {
        Some(panels) => panels,
        cache => cache.insert(path.rational_unit_panels(ctx)?),
    };
    let Some(panels) = panels else {
        if let Some(panels) = path.weighted_panels(ctx, bits)? {
            return enclose_weighted_path(ctx, Some(panels), bits);
        }
        return enclose_logarithmic_path(ctx, path, bits);
    };
    let zero = Rational::ZERO;
    let one = Rational::from_integer(Integer::ONE);
    let mut total = Ball::from_integer(&Integer::ZERO, bits)?;
    for &panel in panels.iter() {
        let Some(part) = integrate_real(ctx, panel, &zero, &one, bits)? else {
            return Ok(None);
        };
        total = total.add(&part, bits)?;
    }
    Ok(Some(total))
}

fn enclose_logarithmic_path(
    ctx: &Ctx<'_>,
    path: &verin_integration::NumericPath,
    bits: u64,
) -> Result<Option<Ball>, Error> {
    use verin_arithmetic::Integer;
    let Some(rays) = path.logarithmic_rays(ctx, bits)? else {
        return Ok(None);
    };
    let mut total = Ball::from_integer(&Integer::ZERO, bits)?;
    let two = Rational::from_integer(Integer::from_i64(2));
    for ray in rays {
        let mut a = Rational::ZERO;
        let mut b = Rational::from_integer(Integer::ONE);
        loop {
            ctx.check()?;
            let Some(part) = verin_checking::checkers::integrate_real(ctx, ray.body, &a, &b, bits)?
            else {
                return Ok(None);
            };
            total = total.add(&part, bits)?;
            if b >= ray.cutoff {
                break;
            }
            a = b;
            b = a.multiply(&two, ctx.run())?;
        }
        let Some(regular) = verin_checking::checkers::integrate_real(
            ctx,
            ray.regular_tail,
            &Rational::ZERO,
            &Rational::from_integer(Integer::ONE),
            bits,
        )?
        else {
            return Ok(None);
        };
        let Some(correction) = enclose_real_constant(ctx, ray.correction, bits)? else {
            return Ok(None);
        };
        total = total.add(&regular, bits)?.add(&correction, bits)?;
        let (radius, _) = Dyadic::from_rational(
            &ray.error,
            bits,
            Rounding::TowardPositiveInfinity,
            ctx.run(),
        )?;
        total = total.add(&Ball::new(Dyadic::ZERO, &radius)?, bits)?;
    }
    Ok(Some(total))
}

fn enclose_weighted_path(
    ctx: &Ctx<'_>,
    panels: Option<Vec<verin_integration::NumericWavePanel>>,
    bits: u64,
) -> Result<Option<Ball>, Error> {
    let Some(panels) = panels else {
        return Ok(None);
    };
    let mut total = Ball::from_integer(&verin_arithmetic::Integer::ZERO, bits)?;
    for panel in panels {
        let mut a = Rational::ZERO;
        while a < panel.cutoff {
            ctx.check()?;
            let b = a
                .add(&panel.panel_width, ctx.run())?
                .min(panel.cutoff.clone());
            let (body, b) = match &panel.patch {
                Some(patch) if a < patch.start => (panel.body, b.min(patch.start.clone())),
                Some(patch) if a < patch.end => (patch.body, b.min(patch.end.clone())),
                _ => (panel.body, b),
            };
            let Some(area) = verin_checking::checkers::integrate_real(ctx, body, &a, &b, bits)?
            else {
                return Ok(None);
            };
            total = total.add(&area, bits)?;
            a = b;
        }
        let Some(correction) = enclose_real_constant(ctx, panel.correction, bits)? else {
            return Ok(None);
        };
        let (radius, _) = Dyadic::from_rational(
            &panel.error,
            bits,
            Rounding::TowardPositiveInfinity,
            ctx.run(),
        )?;
        let tail = correction.add(&Ball::new(Dyadic::ZERO, &radius)?, bits)?;
        total = total.add(&tail, bits)?;
    }
    Ok(Some(total))
}

fn enclose_real_constant(ctx: &Ctx<'_>, value: Expr, bits: u64) -> Result<Option<Ball>, Error> {
    Ok(match evaluate_closed(ctx, value, bits)? {
        ClosedEvaluation::Real(RealComponent::Enclosed(v)) => Some(v),
        ClosedEvaluation::Real(RealComponent::Exact(v)) => {
            Some(Ball::from_rational(&v, bits, ctx.run())?)
        }
        _ => None,
    })
}

fn enclose_complex_wave(
    ctx: &Ctx<'_>,
    path: &verin_integration::NumericPath,
    [(real, real_odd), (imaginary, imaginary_odd)]: [(Expr, bool); 2],
    bits: u64,
) -> Result<Option<ClosedEvaluation>, Error> {
    let enclose = |body, odd| {
        let part = verin_integration::NumericPath {
            body,
            lower: path.lower.clone(),
            upper: path.upper.clone(),
            reversed: path.reversed,
        };
        let ball = enclose_weighted_path(ctx, part.weighted_panels(ctx, bits)?, bits)?;
        Ok::<_, Error>(ball.map(|ball| {
            if odd {
                RealComponent::Exact(Rational::ZERO)
            } else {
                RealComponent::Enclosed(if path.reversed { ball.negate() } else { ball })
            }
        }))
    };
    let Some(real) = enclose(real, real_odd)? else {
        return Ok(None);
    };
    let Some(imaginary) = enclose(imaginary, imaginary_odd)? else {
        return Ok(None);
    };
    Ok(Some(ClosedEvaluation::Complex(Box::new([real, imaginary]))))
}

pub(crate) fn refine<T>(
    ctx: &Ctx<'_>,
    source: Expr,
    target: u64,
    test: impl Fn(ClosedEvaluation) -> Result<Option<T>, Error>,
) -> Result<T, Error> {
    let mut source = numeric_source(ctx, source)?;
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
    let wave = match &integral {
        Some(path) => path.complex_wave_parts(ctx)?,
        None => None,
    };
    let mut rational_panels = None;
    let mut work = (target + 16).min(precision::MAXIMUM);
    loop {
        ctx.check()?;
        let result = match &sum {
            Some(sum) => crate::summation::enclose(ctx, sum, work)?,
            None => {
                if let Some(path) = &integral {
                    let failure = || {
                        precision::not_reached(
                            "certified quadrature could not enclose this integral",
                        )
                    };
                    if let Some(parts) = wave {
                        enclose_complex_wave(ctx, path, parts, work)?.ok_or_else(failure)?
                    } else {
                        let ball = enclose_path(ctx, path, work, &mut rational_panels)?
                            .ok_or_else(failure)?;
                        ClosedEvaluation::Real(RealComponent::Enclosed(if path.reversed {
                            ball.negate()
                        } else {
                            ball
                        }))
                    }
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
