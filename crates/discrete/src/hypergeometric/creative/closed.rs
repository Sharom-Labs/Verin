//! Turn an order-one recurrence into a closed form only after proving the
//! proposed term has the same shift and enough initial values to determine
//! the result. A zero leading coefficient never licenses induction.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView, Rational};

use crate::{binder, div, int};

use super::{Poly, Proof, add, affine, constant, mul, shift};

/// A rational base raised to n, optionally times (m n)!/(n!)^m.
/// These are candidates for a closed first-order solution, not summand
/// matches. They work regardless of how the recurrence was discovered.
struct Shape {
    base: Rational,
    m: i64,
}

impl Shape {
    fn value(&self, ctx: &Ctx<'_>, n: Expr, initial: Expr) -> Result<Option<Expr>, Error> {
        let mut value = ctx.multiply(initial, ctx.power(ctx.rational(self.base.clone())?, n)?)?;
        if self.m != 0 {
            let Some(factorial) = ctx.registry().function("factorial") else {
                return Ok(None);
            };
            let mn = ctx.multiply(int(ctx, self.m)?, n)?;
            let numerator = ctx.construct(factorial, &[mn])?;
            let denominator = ctx.power(ctx.construct(factorial, &[n])?, int(ctx, self.m)?)?;
            value = ctx.multiply(value, div(ctx, numerator, denominator)?)?;
        }
        Ok(Some(value))
    }
}

fn recognize(ctx: &Ctx<'_>, a: &Poly, b: &Poly) -> Result<Option<Shape>, Error> {
    let mut den = constant(ctx, Rational::ONE)?;
    let mut num = den.clone();
    let n_plus_one = affine(ctx, [1, 1, 0])?;
    for m in 0..=6 {
        if m == 1 {
            continue;
        }
        if m >= 2 {
            den = mul(ctx, &den, &n_plus_one)?;
            if m == 2 {
                den = mul(ctx, &den, &n_plus_one)?;
            }
            num = constant(ctx, Rational::ONE)?;
            for i in 1..=m {
                num = mul(ctx, &num, &affine(ctx, [i, m, 0])?)?;
            }
        }
        let lhs = mul(ctx, a, &den)?;
        let rhs = mul(ctx, b, &num)?;
        let (Some((lm, lc)), Some((rm, rc))) = (lhs.leading_term(), rhs.leading_term()) else {
            continue;
        };
        if lm != rm {
            continue;
        }
        let base = lc.negate().divide(rc, ctx.run())?;
        if !base.is_zero()
            && add(ctx, &lhs, &mul(ctx, &rhs, &constant(ctx, base.clone())?)?)?.is_zero()
        {
            return Ok(Some(Shape { base, m }));
        }
    }
    Ok(None)
}

fn finite_prefix(
    ctx: &Ctx<'_>,
    body: Expr,
    b: Expr,
    n: Expr,
    j: i64,
) -> Result<Option<Expr>, Error> {
    let x = int(ctx, j)?;
    let bound = verin_rewriting::substitute_exact(ctx, b, &[(n, x)])?;
    let NodeView::Integer(bound) = ctx.view(bound)? else {
        return Ok(None);
    };
    let Some(bound) = bound.to_i64().filter(|&b| (0..=32).contains(&b)) else {
        return Ok(None);
    };
    let specialized = verin_rewriting::substitute_exact(ctx, body, &[(n, x)])?;
    let mut sum = int(ctx, 0)?;
    for k in 0..=bound {
        let item = binder::instantiate(ctx, specialized, &[int(ctx, k)?])?;
        sum = ctx.add(sum, item)?;
    }
    Ok(Some(sum))
}

mod gamma;

/// Prove a nonzero tail by shifting to a polynomial whose constant and
/// other nonzero coefficients have one sign. This is sufficient, not a
/// claim that a failure to find such a shift implies a singularity.
fn regular_start(ctx: &Ctx<'_>, p: &Poly) -> Result<Option<i64>, Error> {
    for start in 0..=4 {
        let shifted = shift(ctx, p, 0, start)?;
        let sign = shifted
            .terms()
            .iter()
            .find(|(m, _)| m.exponents() == [0, 0])
            .map_or(0, |(_, q)| q.signum());
        if sign != 0 && shifted.terms().iter().all(|(_, q)| q.signum() == sign) {
            return Ok(Some(start));
        }
    }
    Ok(None)
}

/// Initial data at a singular step cannot be inferred from earlier data.
/// Enumerate each value through `start` directly and use the answer only
/// on the tail where induction is valid.
fn with_prefix(ctx: &Ctx<'_>, n: Expr, prefix: &[Expr], tail: Expr) -> Result<Expr, Error> {
    if prefix.is_empty() {
        return Ok(tail);
    }
    let mut cases = Vec::with_capacity(2 * (prefix.len() + 1));
    for (j, &value) in prefix.iter().enumerate() {
        cases.extend([
            value,
            ctx.construct_builtin(B::Equal, &[n, int(ctx, j as i64)?])?,
        ]);
    }
    cases.extend([tail, ctx.construct_builtin(B::True, &[])?]);
    ctx.construct_builtin(B::Piecewise, &cases)
}

pub(super) fn value(
    ctx: &Ctx<'_>,
    proof: &Proof,
    body: Expr,
    b: Expr,
    n: Expr,
) -> Result<Option<Expr>, Error> {
    let [a, leading] = proof.c.as_slice() else {
        return Ok(None);
    };
    let Some(start) = regular_start(ctx, leading)? else {
        return Ok(None);
    };
    let Some(shape) = recognize(ctx, a, leading)? else {
        return gamma::value(ctx, a, leading, body, b, n, start);
    };
    let Some(initial) = finite_prefix(ctx, body, b, n, 0)? else {
        return Ok(None);
    };
    for j in 1..=start {
        let Some(expected) = shape.value(ctx, int(ctx, j)?, initial)? else {
            return Ok(None);
        };
        if finite_prefix(ctx, body, b, n, j)? != Some(expected) {
            return Ok(None);
        }
    }
    shape.value(ctx, n, initial)
}
