//! Sum a finite prefix with outward rounding, then enclose all omitted terms.

use verin_arithmetic::{Ball, Dyadic, Integer, Rational};
use verin_calculus::NumericSum;
use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};
use verin_kernel::{Ctx, Error, Expr};

pub(crate) fn enclose(
    ctx: &Ctx<'_>,
    sum: &NumericSum,
    bits: u64,
) -> Result<ClosedEvaluation, Error> {
    match sum {
        NumericSum::Unsupported => Ok(ClosedEvaluation::Unsupported),
        NumericSum::Finite(terms) => finite(ctx, terms, bits),
        NumericSum::Geometric(tails) => geometric(ctx, tails, bits),
        NumericSum::InversePowers(terms) => crate::power_tails::enclose(ctx, terms, bits),
    }
}

fn finite(ctx: &Ctx<'_>, terms: &[Expr], bits: u64) -> Result<ClosedEvaluation, Error> {
    use ClosedEvaluation::{Complex, Real, Undecided, Unsupported};
    use RealComponent::{Enclosed, Exact};
    let mut re = Exact(Rational::ZERO);
    let mut im = Exact(Rational::ZERO);
    for &term in terms {
        ctx.check()?;
        match evaluate_closed(ctx, term, bits)? {
            Real(real) => re = add(ctx, re, real, bits)?,
            Complex(parts) => {
                let [real, imaginary] = *parts;
                re = add(ctx, re, real, bits)?;
                im = add(ctx, im, imaginary, bits)?;
            }
            Undecided => return Ok(Undecided),
            Unsupported => return Ok(Unsupported),
        }
    }
    Ok(match &im {
        Exact(n) if n.is_zero() => Real(re),
        Enclosed(ball) if ball.is_exact() && ball.contains_zero() => Real(re),
        Enclosed(ball) if ball.contains_zero() => Undecided,
        _ => Complex(Box::new([re, im])),
    })
}

fn add(
    ctx: &Ctx<'_>,
    a: RealComponent,
    b: RealComponent,
    bits: u64,
) -> Result<RealComponent, Error> {
    use RealComponent::{Enclosed, Exact};
    let ball = |v| match v {
        Exact(r) => Ball::from_rational(&r, bits, ctx.run()),
        Enclosed(b) => Ok(b),
    };
    match (a, b) {
        (Exact(a), Exact(b)) => Ok(Exact(a.add(&b, ctx.run())?)),
        (a, b) => Ok(Enclosed(ball(a)?.add(&ball(b)?, bits)?)),
    }
}

fn geometric(
    ctx: &Ctx<'_>,
    tails: &[(Rational, Rational)],
    bits: u64,
) -> Result<ClosedEvaluation, Error> {
    let mut total = Ball::from_dyadic(Dyadic::ZERO);
    let one = Rational::from_integer(Integer::ONE);
    let one_ball = Ball::from_dyadic(Dyadic::from_integer(&Integer::ONE));
    let multiply = |a: &Ball, b: &Ball| a.multiply(b, bits, ctx.run());
    for (first, ratio) in tails {
        let first = Ball::from_rational(first, bits, ctx.run())?;
        let reciprocal_gap = one.subtract(&ratio.abs(), ctx.run())?.reciprocal()?;
        let gap = Ball::from_rational(&reciprocal_gap, bits, ctx.run())?;
        let mut power = Ball::from_rational(ratio, bits, ctx.run())?;
        let mut prefix = first.clone();
        let tolerance = Dyadic::from_parts(
            Integer::ONE,
            first.midpoint().exponent() + first.midpoint().mantissa().bit_length() as i64
                - bits as i64,
        )?;
        let mut enclosure = None;
        // Invariant for N=2^j: prefix encloses the first N terms and power
        // encloses r^N. The next N terms are the same block scaled by r^N.
        // The infinite remainder has magnitude at most |first*r^N|/(1-|r|).
        for _ in 0..32 {
            ctx.check()?;
            let omitted = multiply(&multiply(&first, &power)?, &gap)?;
            // Test the magnitude as dyadics before expanding to a rational:
            // a rapidly contracting power can have a very negative exponent.
            let half = Dyadic::from_parts(Integer::ONE, tolerance.exponent() - 1)?;
            if omitted.midpoint().abs() <= half && *omitted.radius() <= half {
                enclosure = Some(prefix.add(&Ball::new(Dyadic::ZERO, &tolerance)?, bits)?);
                break;
            }
            prefix = multiply(&prefix, &one_ball.add(&power, bits)?)?;
            power = multiply(&power, &power)?;
        }
        let Some(enclosure) = enclosure else {
            return Ok(ClosedEvaluation::Undecided);
        };
        total = total.add(&enclosure, bits)?;
    }
    Ok(ClosedEvaluation::Real(RealComponent::Enclosed(total)))
}
