//! Commensurate affine exponential modes share a rational coordinate.
//! The offset stays in the coefficient field; no logarithm is inverted.

use super::*;
use verin_kernel::{Rational, SymbolOptions};
use verin_rewriting::{is_complete, substitute_exact};

fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

pub(super) fn integrate(
    b: &Builder<'_, '_>,
    e: Expr,
    heads: &[(Expr, Expr, bool)],
) -> Result<Option<Expr>, Error> {
    let ctx = b.ctx;
    let x = b.variable;
    if !b.real || heads.is_empty() || heads.len() > 8 {
        return Ok(None);
    }
    let mut dep = Dependence::new(x);
    let mut modes = vec![];
    let zero = b.integer(0)?;
    let mut denominator = 1;
    for &(mode, u, exp) in heads {
        if !exp
            || !b
                .ctx
                .facts(u)?
                .domain
                .standard
                .contains(verin_kernel::StandardDomain::REALS)
        {
            return Ok(None);
        }
        let mut slope = None;
        let mut constants = vec![];
        for term in args(ctx, u, B::Add)? {
            if !dep.mentions(ctx, term)? {
                constants.push(term);
                continue;
            }
            if slope.is_some() {
                return Ok(None);
            }
            let factors = args(ctx, term, B::Multiply)?;
            let (n, d) = match factors.as_slice() {
                [v] if *v == x => (1, 1),
                [v, w] if *v == x || *w == x => {
                    let k = if *v == x { *w } else { *v };
                    match ctx.view(k)? {
                        NodeView::Integer(v) => (v.to_i64().unwrap_or(0), 1),
                        NodeView::Rational(v) => (
                            v.numerator().to_i64().unwrap_or(0),
                            v.denominator().to_i64().unwrap_or(0),
                        ),
                        _ => return Ok(None),
                    }
                }
                _ => return Ok(None),
            };
            if n == 0 || n.unsigned_abs() > 32 || !(1..=32).contains(&d) {
                return Ok(None);
            }
            denominator = denominator / gcd(denominator, d) * d;
            if denominator > 64 {
                return Ok(None);
            }
            slope = Some((n, d));
        }
        let Some((n, d)) = slope else {
            return Ok(None);
        };
        modes.push((mode, n, d, b.add(&constants)?));
    }
    // Choose the largest positive common rate λ so every exponent is
    // an integer power of t=exp(λ x). Bound the resulting degrees.
    let numerator = modes
        .iter()
        .map(|&(_, n, d, _)| (n * (denominator / d)).abs())
        .fold(0, gcd);
    let rate = b.rational(&Rational::new(
        Integer::from_i64(numerator),
        Integer::from_i64(denominator),
        ctx.run(),
    )?)?;
    let positive = ctx
        .registry()
        .function("PositiveReals")
        .ok_or_else(|| crate::internal("positive coordinate domain is not registered"))?;
    let t = ctx.fresh_symbol(
        u32::MAX - 120,
        SymbolOptions {
            domain: Some(ctx.construct(positive, &[])?),
            ..Default::default()
        },
    )?;
    let mut replacements = vec![];
    for (mode, n, d, offset) in modes {
        let exponent = n * (denominator / d) / numerator;
        if exponent.unsigned_abs() > 16 {
            return Ok(None);
        }
        let power = ctx.power(t, b.integer(exponent)?)?;
        let v = if offset == zero {
            power
        } else {
            ctx.multiply(b.function("exp", offset)?, power)?
        };
        replacements.push((mode, v));
    }
    let reduced = substitute_exact(ctx, e, &replacements)?;
    if dep.mentions(ctx, reduced)? {
        return Ok(None);
    }
    let differential = b.divide(reduced, ctx.multiply(rate, t)?)?;
    let (body, guards) = match ctx.view(differential)? {
        NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
        _ => (differential, vec![]),
    };
    for &condition in &guards {
        if dep.mentions(ctx, condition)? {
            return Ok(None);
        }
    }
    let mut dep_t = Dependence::new(t);
    let Some(parameters) = reading::parameters(ctx, &mut dep_t, body)? else {
        return Ok(None);
    };
    if parameters.len() > 4 {
        return Ok(None);
    }
    let field = K::new(ctx, parameters.len());
    let f = reading::read(&field, &dep_t, &parameters, body)?;
    if f.numerator.degree_or_zero() > 24
        || f.denominator.degree_or_zero() > 16
        || f.denominator.is_zero()
    {
        return Ok(None);
    }
    let lower = Integrator {
        ctx,
        variable: t,
        method: crate::operation::Method::Algorithms,
        rubi_depth: None,
        citations: Default::default(),
        partial_guards: None,
    };
    let Some(v) = lower.solve(body, 0)? else {
        return Ok(None);
    };
    if !is_complete(ctx, v)? {
        return Ok(None);
    }
    let at = b.function("exp", ctx.multiply(rate, x)?)?;
    substitute_exact(ctx, ctx.guarded(v, &guards)?, &[(t, at)]).map(Some)
}
