//! The first-order shift quotient is a ratio of univariate polynomials.
//! Their exact roots (including multiplicities) turn it into a product of
//! linear factors. Gamma's shift law solves each factor individually.

use verin_kernel::{Ctx, Error, ErrorKind, Expr, FactBits, Facts, FunctionId, Value};

use crate::{div, int, sub};

use super::{Poly, finite_prefix, regular_start, with_prefix};
use crate::hypergeometric::creative::{degree, expression};

struct GammaQuotient<'a> {
    gamma: FunctionId,
    numerator_roots: &'a [Expr],
    denominator_roots: &'a [Expr],
}

impl GammaQuotient<'_> {
    /// This is called only at integers on the proved regular tail, so none
    /// of the arguments can hit a Gamma pole. Gamma has no zeros there.
    fn at(&self, ctx: &Ctx<'_>, n: Expr) -> Result<Expr, Error> {
        let product = |roots: &[Expr]| {
            roots.iter().try_fold(int(ctx, 1)?, |p, &root| {
                ctx.multiply(p, ctx.construct(self.gamma, &[sub(ctx, n, root)?])?)
            })
        };
        divide_nonzero(
            ctx,
            product(self.numerator_roots)?,
            product(self.denominator_roots)?,
        )
    }
}

fn divide_nonzero(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    let nonzero = Facts {
        bits: FactBits(FactBits::NONZERO),
        ..Facts::default()
    };
    ctx.with_assumed_facts(&[(b, nonzero)], |ctx| div(ctx, a, b))
}

fn roots(ctx: &Ctx<'_>, p: &Poly, n: Expr) -> Result<Option<Vec<Expr>>, Error> {
    let deg = degree(p, 0) as usize;
    if deg == 0 {
        return Ok(Some(Vec::new()));
    }
    let p = expression(ctx, p, n, ctx.slot(0)?)?;
    let result = ctx.call_named("all_roots", &[Value::Expr(p), Value::Expr(n)]);
    let items = match result {
        Ok(Value::List(items)) if items.len() == deg => items,
        Err(error) if matches!(error.kind, ErrorKind::Interrupted { .. }) => return Err(error),
        _ => return Ok(None),
    };
    let results: Option<Vec<_>> = items
        .into_iter()
        .map(|v| {
            if let Value::Expr(root) = v {
                Some(root)
            } else {
                None
            }
        })
        .collect();
    Ok(results)
}

pub(super) fn value(
    ctx: &Ctx<'_>,
    a: &Poly,
    leading: &Poly,
    body: Expr,
    b: Expr,
    n: Expr,
    start: i64,
) -> Result<Option<Expr>, Error> {
    let Some((_, lc)) = leading.leading_term() else {
        return Ok(None);
    };
    let (tail, prefix) = if let Some((_, ac)) = a.leading_term() {
        let Some(gamma) = ctx.registry().function("gamma") else {
            return Ok(None);
        };
        if ctx.operation("all_roots").is_none() {
            return Ok(None);
        }
        // Avoid poles in the numerator as well as the denominator: a real
        // root r with r >= start would make Gamma(n-r) unsafe at some n.
        let Some(a_start) = regular_start(ctx, a)? else {
            return Ok(None);
        };
        let start = start.max(a_start);
        let Some(initial) = finite_prefix(ctx, body, b, n, start)? else {
            return Ok(None);
        };
        let Some(numerator_roots) = roots(ctx, a, n)? else {
            return Ok(None);
        };
        let Some(denominator_roots) = roots(ctx, leading, n)? else {
            return Ok(None);
        };
        let quotient = GammaQuotient {
            gamma,
            numerator_roots: &numerator_roots,
            denominator_roots: &denominator_roots,
        };
        let s = int(ctx, start)?;
        let base = ctx.rational(ac.negate().divide(lc, ctx.run())?)?;
        let tail = ctx.multiply(
            initial,
            ctx.multiply(
                ctx.power(base, sub(ctx, n, s)?)?,
                divide_nonzero(ctx, quotient.at(ctx, n)?, quotient.at(ctx, s)?)?,
            )?,
        )?;
        (tail, start)
    } else {
        // If the unshifted coefficient is zero identically, the recurrence
        // forces S(n+1)=0 on the regular tail, regardless of S(start).
        (int(ctx, 0)?, start + 1)
    };
    let Some(values) = (0..prefix)
        .map(|j| finite_prefix(ctx, body, b, n, j))
        .collect::<Result<Option<Vec<_>>, _>>()?
    else {
        return Ok(None);
    };
    with_prefix(ctx, n, &values, tail).map(Some)
}
