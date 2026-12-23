//! Convergence of right-infinite partial fractions. A simple-pole sum has
//! the asymptotic c/n + O(n^-2). We only form digamma differences after the
//! leading coefficient has canceled, never finite values of divergent terms.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, Integer, NodeView, Rational};

use crate::geometric;

use super::{MAX_SPAN, Pole, int, one, partial_fractions, rational, sub, telescoping};

pub(super) fn sum(ctx: &Ctx<'_>, lambda: Expr, a: Expr) -> Result<Option<Expr>, Error> {
    let Some(start) = rational(ctx, a)?.filter(Rational::is_integer) else {
        return Ok(None);
    };
    if let Some(poles) = partial_fractions(ctx, lambda, a, None)? {
        if let Some(value) = telescoping(ctx, &poles, a, None)? {
            return Ok(Some(value));
        }
        return limit(ctx, &poles, &start);
    }
    alternating(ctx, lambda, a, &start)
}

fn alternating(
    ctx: &Ctx<'_>,
    lambda: Expr,
    a: Expr,
    start: &Rational,
) -> Result<Option<Expr>, Error> {
    let NodeView::Lambda { arity: 1, body } = ctx.view(lambda)? else {
        return Ok(None);
    };
    let parts = match ctx.view(body)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Multiply.id() => arguments,
        _ => return Ok(None),
    };
    for (i, &part) in parts.iter().enumerate() {
        let Some(g) = geometric::term(ctx, part, 0)? else {
            continue;
        };
        if g.ratio != one().negate() {
            continue;
        }
        let mut rest = int(ctx, 1)?;
        for (j, &factor) in parts.iter().enumerate() {
            if i != j {
                rest = ctx.multiply(rest, factor)?;
            }
        }
        let Some(poles) = partial_fractions(ctx, ctx.lambda(1, rest)?, a, None)? else {
            return Ok(None);
        };
        let run = ctx.run();
        let two = Rational::from_integer(Integer::from_i64(2));
        let odd = !start
            .numerator()
            .divide_floor(two.numerator(), run)?
            .1
            .is_zero();
        let first = if odd {
            g.coefficient.negate()
        } else {
            g.coefficient
        };
        // Pair consecutive terms, preserving original order. The unpaired
        // last term tends to zero since every rational summand is proper.
        let mut paired = Vec::with_capacity(2 * poles.len());
        for p in poles {
            let at = p.at.subtract(start, run)?;
            let c = first
                .multiply(&p.coefficient, run)?
                .divide(&two.power(p.order, run)?, run)?;
            paired.push(Pole {
                at: at.divide(&two, run)?,
                order: p.order,
                coefficient: c.clone(),
            });
            paired.push(Pole {
                at: at.subtract(&one(), run)?.divide(&two, run)?,
                order: p.order,
                coefficient: c.negate(),
            });
        }
        return limit(ctx, &paired, &Rational::ZERO);
    }
    Ok(None)
}

fn limit(ctx: &Ctx<'_>, poles: &[Pole], start: &Rational) -> Result<Option<Expr>, Error> {
    let run = ctx.run();
    let mut residue = Rational::ZERO;
    for p in poles.iter().filter(|p| p.order == 1) {
        residue = residue.add(&p.coefficient, run)?;
    }
    if !residue.is_zero() {
        let head = if residue.signum() > 0 {
            B::Infinity
        } else {
            B::NegativeInfinity
        };
        return ctx.construct_builtin(head, &[]).map(Some);
    }

    let mut answer = int(ctx, 0)?;
    let unit = one();
    for p in poles {
        if p.coefficient.is_zero() {
            continue;
        }
        let mut q = start.subtract(&p.at, run)?;
        let mut prefix = Rational::ZERO;
        let mut steps = 0;
        // Nonpositive offsets can occur for poles between integer indices.
        // Move forward a finite number of terms to use a positive shift.
        while q.signum() <= 0 {
            if q.is_zero() || steps == MAX_SPAN {
                return Ok(None);
            }
            ctx.check()?;
            prefix = prefix.add(&q.power(-p.order, run)?, run)?;
            q = q.add(&unit, run)?;
            steps += 1;
        }
        let Some(tail) = (if p.order == 1 {
            digamma_difference(ctx, &q)?
        } else {
            zeta(ctx, &q, p.order)?
        }) else {
            return Ok(None);
        };
        let term = ctx.add(ctx.rational(prefix)?, tail)?;
        // Distribute scalar weights over the small recurrence expressions
        // so shared constants cancel exactly rather than numerically.
        let parts = match ctx.view(term)? {
            NodeView::Call {
                function,
                arguments,
            } if function == B::Add.id() => arguments,
            _ => std::slice::from_ref(&term),
        };
        for &item in parts {
            answer = ctx.add(
                answer,
                ctx.multiply(ctx.rational(p.coefficient.clone())?, item)?,
            )?;
        }
    }
    Ok(Some(answer))
}

/// psi(1) - psi(q), with the reference chosen identically for every pole.
fn digamma_difference(ctx: &Ctx<'_>, q: &Rational) -> Result<Option<Expr>, Error> {
    let q_den = q.denominator().to_i64();
    if matches!(q_den, Some(1 | 2 | 4)) && q.numerator().to_i64().is_some_and(|n| n <= MAX_SPAN) {
        let run = ctx.run();
        let unit = one();
        let mut q = q.clone();
        let mut correction = Rational::ZERO;
        while q.subtract(&unit, run)?.signum() > 0 {
            ctx.check()?;
            q = q.subtract(&unit, run)?;
            correction = correction.subtract(&q.reciprocal()?, run)?;
        }
        let mut result = ctx.rational(correction)?;
        if q == unit {
            return Ok(Some(result));
        }
        // Duplication at 1/2; duplication and reflection for 1/4, 3/4.
        let log_two = ctx.construct_builtin(B::Log, &[int(ctx, 2)?])?;
        if q_den == Some(2) {
            return ctx
                .add(result, ctx.multiply(int(ctx, 2)?, log_two)?)
                .map(Some);
        }
        let Some(pi) = ctx.registry().function("pi") else {
            return Ok(None);
        };
        let c = if q.numerator() == &Integer::ONE {
            1
        } else {
            -1
        };
        let signed_half = ctx.rational(Rational::from_i128_ratio(c, 2)?)?;
        result = ctx.add(result, ctx.multiply(int(ctx, 3)?, log_two)?)?;
        return ctx
            .add(result, ctx.multiply(signed_half, ctx.construct(pi, &[])?)?)
            .map(Some);
    }
    let Some(psi) = ctx.registry().function("polygamma") else {
        return Ok(None);
    };
    let zero = int(ctx, 0)?;
    sub(
        ctx,
        ctx.construct(psi, &[int(ctx, 1)?, zero])?,
        ctx.construct(psi, &[ctx.rational(q.clone())?, zero])?,
    )
    .map(Some)
}

fn zeta(ctx: &Ctx<'_>, q: &Rational, order: i64) -> Result<Option<Expr>, Error> {
    let Some(head) = ctx.registry().function("zeta_function") else {
        return Ok(None);
    };
    let run = ctx.run();
    let unit = one();
    let mut q = q.clone();
    let mut correction = Rational::ZERO;
    if matches!(q.denominator().to_i64(), Some(1 | 2))
        && q.numerator().to_i64().is_some_and(|n| n <= MAX_SPAN)
    {
        while q.subtract(&unit, run)?.signum() > 0 {
            ctx.check()?;
            q = q.subtract(&unit, run)?;
            correction = correction.subtract(&q.power(-order, run)?, run)?;
        }
    }
    let s = int(ctx, order)?;
    let value = if q == unit {
        ctx.construct(head, &[s])?
    } else if q == Rational::from_i128_ratio(1, 2)? {
        // The half-shift selects the odd denominators of an absolutely
        // convergent series, so no conditional series is rearranged.
        let two = Rational::from_integer(Integer::from_i64(2));
        let c = two.power(order, run)?.subtract(&unit, run)?;
        ctx.multiply(ctx.rational(c)?, ctx.construct(head, &[s])?)?
    } else {
        ctx.construct(head, &[s, ctx.rational(q)?])?
    };
    ctx.add(value, ctx.rational(correction)?).map(Some)
}
