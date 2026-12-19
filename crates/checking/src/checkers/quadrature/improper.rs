use super::*;

#[doc(hidden)]
pub fn integrate_improper_real(
    ctx: &Ctx<'_>,
    body: Expr,
    a: Option<&Rational>,
    b: Option<&Rational>,
    bits: u64,
) -> Result<Option<Ball>, Error> {
    // Reciprocal coordinates map a one-sided inverse-power tail to a
    // bounded polynomial. Use quadrature there, not a symbolic primitive.
    if let NodeView::Call {
        function,
        arguments: [base, exponent],
    } = ctx.view(body)?
        && function == B::Power.id()
        && matches!(ctx.view(*base)?, NodeView::Slot(0))
        && let NodeView::Integer(n) = ctx.view(*exponent)?
        && let Some(p) = n.to_i64().filter(|p| (-64..=-2).contains(p))
    {
        let (endpoint, negative) = match (a, b) {
            (Some(a), None) if a.signum() > 0 => (a, false),
            (None, Some(b)) if b.signum() < 0 => (b, true),
            _ => return Ok(None),
        };
        let substituted = ctx.power(*base, ctx.integer(Integer::from_i64(-p - 2))?)?;
        let mut ball = integrate_real(
            ctx,
            substituted,
            &Rational::ZERO,
            &endpoint.abs().reciprocal()?,
            bits,
        )?;
        if negative && p % 2 != 0 {
            ball = ball.map(|v| v.negate());
        }
        return Ok(ball);
    }
    let NodeView::Call {
        function,
        arguments: [exponent],
    } = ctx.view(body)?
    else {
        return Ok(None);
    };
    if function != B::Exp.id() {
        return Ok(None);
    }
    let Some([_, linear, quadratic]) = coefficients(ctx, *exponent)? else {
        return Ok(None);
    };
    if quadratic.signum() > 0 {
        return Ok(None);
    }
    let truncation = |side, other| tail(ctx, body, [&linear, &quadratic], side, other, bits);
    let Some((a, left)) = a.map_or_else(
        || truncation(-1, b),
        |a| Ok(Some((a.clone(), Dyadic::ZERO))),
    )?
    else {
        return Ok(None);
    };
    let Some((b, right)) = b.map_or_else(
        || truncation(1, Some(&a)),
        |b| Ok(Some((b.clone(), Dyadic::ZERO))),
    )?
    else {
        return Ok(None);
    };
    let Some(area) = integrate_real(ctx, body, &a, &b, bits)? else {
        return Ok(None);
    };
    let extra =
        Ball::new(Dyadic::ZERO, &left)?.add(&Ball::new(Dyadic::ZERO, &right)?, bits + 16)?;
    Ok(Some(area.add(&extra, bits + 16)?))
}

fn coefficients(ctx: &Ctx<'_>, e: Expr) -> Result<Option<[Rational; 3]>, Error> {
    let zero = || Rational::ZERO;
    let one = || Rational::from_integer(Integer::ONE);
    let r = ctx.run();
    Ok(Some(match ctx.view(e)? {
        NodeView::Slot(0) => [zero(), one(), zero()],
        NodeView::Integer(n) => [Rational::from_integer(n.clone()), zero(), zero()],
        NodeView::Rational(q) => [q.clone(), zero(), zero()],
        NodeView::Call {
            function,
            arguments: [base, n],
        } if function == B::Power.id()
            && matches!(ctx.view(*base)?, NodeView::Slot(0))
            && matches!(ctx.view(*n)?, NodeView::Integer(n) if n.to_i64() == Some(2)) =>
        {
            [zero(), zero(), one()]
        }
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() || function == B::Multiply.id() => {
            let mut total = [
                if function == B::Add.id() {
                    zero()
                } else {
                    one()
                },
                zero(),
                zero(),
            ];
            for &term in arguments {
                ctx.check()?;
                let Some(part) = coefficients(ctx, term)? else {
                    return Ok(None);
                };
                if function == B::Add.id() {
                    for k in 0..3 {
                        total[k] = total[k].add(&part[k], r)?;
                    }
                } else {
                    let mut next = [zero(), zero(), zero()];
                    for (i, a) in total.iter().enumerate() {
                        for (j, b) in part.iter().enumerate() {
                            if a.is_zero() || b.is_zero() {
                                continue;
                            }
                            if i + j > 2 {
                                return Ok(None);
                            }
                            next[i + j] = next[i + j].add(&a.multiply(b, r)?, r)?;
                        }
                    }
                    total = next;
                }
            }
            total
        }
        _ => return Ok(None),
    }))
}

fn tail(
    ctx: &Ctx<'_>,
    body: Expr,
    [linear, quadratic]: [&Rational; 2],
    side: i32,
    other: Option<&Rational>,
    bits: u64,
) -> Result<Option<(Rational, Dyadic)>, Error> {
    if quadratic.is_zero() && side * linear.signum() >= 0 {
        return Ok(None);
    }
    let work = bits + 24;
    let target = Dyadic::from_parts(Integer::ONE, 2 - bits as i64)?;
    let unit = Rational::from_integer(Integer::from_i64(i64::from(side)));
    let slope = quadratic.multiply(&Rational::from_integer(Integer::from_i64(2)), ctx.run())?;
    let offset = other.cloned().unwrap_or(Rational::ZERO);
    for k in 0..15 {
        ctx.check()?;
        let distance = Rational::from_integer(Integer::from_i64(1 << k));
        let cutoff = offset.add(&unit.multiply(&distance, ctx.run())?, ctx.run())?;
        let rate = slope
            .multiply(&cutoff, ctx.run())?
            .add(linear, ctx.run())?
            .multiply(&unit, ctx.run())?
            .negate();
        if rate.signum() <= 0 {
            continue;
        }
        let points = IdMap::default();
        let mut evaluation = Evaluator::new(ctx, &points, Some(work), 0).without_function_samples();
        evaluation.bind(
            ctx.slot(0)?,
            Evaluation::Value(super::super::gaussian::Gaussian::real(cutoff.clone())),
        );
        let weight = match evaluation.value(body)? {
            Evaluation::Value(q) if q.is_real() => Ball::from_rational(&q.real, work, ctx.run())?,
            Evaluation::Approximate(b) if b.is_real() => b.real,
            _ => return Ok(None),
        };
        let omitted = weight.multiply(
            &Ball::from_rational(&rate.reciprocal()?, work, ctx.run())?,
            work,
            ctx.run(),
        )?;
        let upper = omitted.enclosure().1;
        let error =
            Dyadic::from_rational(&upper, work, Rounding::TowardPositiveInfinity, ctx.run())?.0;
        if error <= target {
            return Ok(Some((cutoff, error)));
        }
    }
    Ok(None)
}
