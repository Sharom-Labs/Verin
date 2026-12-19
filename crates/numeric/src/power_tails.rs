//! Integral comparison for inverse-power tails, accelerated by enclosing
//! the Euler–Maclaurin remainder. All prefix, integral and correction
//! computations are exact rationals until construction of the output ball.

use verin_arithmetic::{Ball, Dyadic, Integer, Rational, Rounding};
use verin_calculus::InversePower;
use verin_checking::checkers::{ClosedEvaluation, RealComponent};
use verin_kernel::{Ctx, Error};

fn integer(n: i64) -> Rational {
    Rational::from_integer(Integer::from_i64(n))
}

pub(crate) fn enclose(
    ctx: &Ctx<'_>,
    terms: &[InversePower],
    bits: u64,
) -> Result<ClosedEvaluation, Error> {
    if bits > 1024 {
        return Ok(ClosedEvaluation::Unsupported);
    }
    let mut total = Ball::from_dyadic(Dyadic::ZERO);
    let mut bernoulli = vec![integer(1)];
    for term in terms {
        let Some((centre, radius)) = bounds(ctx, term, bits, &mut bernoulli)? else {
            return Ok(ClosedEvaluation::Undecided);
        };
        let centre = Ball::from_rational(&centre, bits, ctx.run())?;
        let radius =
            Dyadic::from_rational(&radius, bits, Rounding::TowardPositiveInfinity, ctx.run())?.0;
        total = total.add(&centre.add(&Ball::new(Dyadic::ZERO, &radius)?, bits)?, bits)?;
    }
    Ok(ClosedEvaluation::Real(RealComponent::Enclosed(total)))
}

fn bounds(
    ctx: &Ctx<'_>,
    term: &InversePower,
    bits: u64,
    bernoulli: &mut Vec<Rational>,
) -> Result<Option<(Rational, Rational)>, Error> {
    let run = ctx.run();
    let p = term.exponent;
    let c = &term.coefficient;
    if c.is_zero() {
        return Ok(Some((Rational::ZERO, Rational::ZERO)));
    }
    let f = |x: &Rational| -> Result<Rational, Error> { Ok(c.multiply(&x.power(-p, run)?, run)?) };
    let first = f(&term.offset)?;
    let tolerance = first
        .abs()
        .multiply(&integer(2).power(-(bits as i64), run)?, run)?;
    let n = (bits / 5 + 8) as i64;
    let mut prefix = first;
    for k in 1..n {
        ctx.check()?;
        prefix = prefix.add(&f(&term.offset.add(&integer(k), run)?)?, run)?;
    }
    let x = term.offset.add(&integer(n), run)?;
    let at_x = f(&x)?;
    let integral = at_x.multiply(&x, run)?.divide(&integer(p - 1), run)?;
    let half_sample = at_x.divide(&integer(2), run)?;
    let mut centre = prefix.add(&integral, run)?.add(&half_sample, run)?;
    // The integral test gives I <= tail <= I+f(n) for c>0 (reversed
    // for c<0). Use this bound directly if it already meets precision.
    if half_sample.abs() <= tolerance {
        return Ok(Some((centre, half_sample.abs())));
    }

    let mut odd_derivative = at_x.multiply(&integer(p), run)?.divide(&x, run)?;
    let mut factorial = integer(2);
    let x2 = x.multiply(&x, run)?;
    let mut periodic_bound = integer(4).divide(&integer(36), run)?;
    for m in 1..=64_i64 {
        ctx.check()?;
        // sup |B_(2m)({t})|/(2m)! <= 2 ζ(2m)/(2π)^(2m)
        // < 4/6^(2m). The integral of |f^(2m)| is |f^(2m-1)(n)|.
        let radius = odd_derivative.abs().multiply(&periodic_bound, run)?;
        let coefficient =
            bernoulli_number(ctx, bernoulli, (2 * m) as usize)?.divide(&factorial, run)?;
        centre = centre.add(&coefficient.multiply(&odd_derivative, run)?, run)?;
        if radius <= tolerance {
            return Ok(Some((centre, radius)));
        }
        odd_derivative = odd_derivative
            .multiply(&integer((p + 2 * m - 1) * (p + 2 * m)), run)?
            .divide(&x2, run)?;
        factorial = factorial.multiply(&integer((2 * m + 1) * (2 * m + 2)), run)?;
        periodic_bound = periodic_bound.divide(&integer(36), run)?;
    }
    Ok(None)
}

fn bernoulli_number<'a>(
    ctx: &Ctx<'_>,
    known: &'a mut Vec<Rational>,
    order: usize,
) -> Result<&'a Rational, Error> {
    let run = ctx.run();
    while known.len() <= order {
        let n = known.len() as i64;
        if n > 1 && n % 2 != 0 {
            known.push(Rational::ZERO);
            continue;
        }
        let mut binomial = integer(1);
        let mut sum = Rational::ZERO;
        for (k, coefficient) in known.iter().enumerate() {
            sum = sum.add(&binomial.multiply(coefficient, run)?, run)?;
            binomial = binomial
                .multiply(&integer(n + 1 - k as i64), run)?
                .divide(&integer(k as i64 + 1), run)?;
        }
        known.push(sum.negate().divide(&integer(n + 1), run)?);
    }
    Ok(&known[order])
}
