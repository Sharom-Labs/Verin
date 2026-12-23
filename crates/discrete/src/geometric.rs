//! A literal geometric progression is proved from the expression tree:
//! multiplying and taking integer powers combines exact bases and affine
//! integer exponents. No finite sequence of samples proves a ratio.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, Integer, NodeView, Rational};

use super::{div, int, rational, sub};

#[derive(Clone)]
pub(super) struct Progression {
    pub(super) coefficient: Rational,
    pub(super) ratio: Rational,
}

pub(super) fn one() -> Rational {
    Rational::from_integer(Integer::ONE)
}

pub(super) fn read(ctx: &Ctx<'_>, lambda: Expr) -> Result<Option<Progression>, Error> {
    read_side(ctx, lambda, 0)
}

fn read_side(ctx: &Ctx<'_>, lambda: Expr, side: i64) -> Result<Option<Progression>, Error> {
    let NodeView::Lambda { arity: 1, body } = ctx.view(lambda)? else {
        return Ok(None);
    };
    term(ctx, body, side)
}

pub(super) fn term(ctx: &Ctx<'_>, e: Expr, side: i64) -> Result<Option<Progression>, Error> {
    ctx.check()?;
    if let Some(coefficient) = rational(ctx, e)? {
        return Ok(Some(Progression {
            coefficient,
            ratio: one(),
        }));
    }
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Multiply.id() => {
            let mut g = Progression {
                coefficient: one(),
                ratio: one(),
            };
            for &item in arguments {
                let Some(part) = term(ctx, item, side)? else {
                    return Ok(None);
                };
                g.coefficient = g.coefficient.multiply(&part.coefficient, ctx.run())?;
                g.ratio = g.ratio.multiply(&part.ratio, ctx.run())?;
            }
            Some(g)
        }
        NodeView::Call {
            function,
            arguments: [base, exponent],
        } if function == B::Power.id() => {
            let Some((a, b)) = affine(ctx, *exponent, side)? else {
                return Ok(None);
            };
            let Some(base) = rational(ctx, *base)?.filter(|q| !q.is_zero()) else {
                return Ok(None);
            };
            Some(Progression {
                coefficient: base.power(a, ctx.run())?,
                ratio: base.power(b, ctx.run())?,
            })
        }
        _ => None,
    })
}

// Bounded integer-affine exponents. Bounds keep this representation
// recognizer from expanding a huge exact literal into an enormous ratio.
pub(super) fn affine(ctx: &Ctx<'_>, e: Expr, side: i64) -> Result<Option<(i64, i64)>, Error> {
    ctx.check()?;
    let value = match ctx.view(e)? {
        NodeView::Slot(0) => (0, 1),
        NodeView::Call {
            function,
            arguments: [value],
        } if function == B::Magnitude.id()
            && side != 0
            && matches!(ctx.view(*value)?, NodeView::Slot(0)) =>
        {
            (0, side)
        }
        NodeView::Integer(n) => {
            let Some(n) = n.to_i64().filter(|n| n.unsigned_abs() <= 4096) else {
                return Ok(None);
            };
            (n, 0)
        }
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() || function == B::Multiply.id() => {
            let sum = function == B::Add.id();
            let (mut a, mut b) = (i64::from(!sum), 0i64);
            for &argument in arguments {
                let Some((c, d)) = affine(ctx, argument, side)? else {
                    return Ok(None);
                };
                if sum {
                    (a, b) = (a + c, b + d);
                } else if b == 0 || d == 0 {
                    (a, b) = (a * c, a * d + b * c);
                } else {
                    return Ok(None);
                }
                if a.unsigned_abs().max(b.unsigned_abs()) > 4096 {
                    return Ok(None);
                }
            }
            (a, b)
        }
        _ => return Ok(None),
    };
    Ok(Some(value))
}

pub(super) fn finite(
    ctx: &Ctx<'_>,
    lambda: Expr,
    start: Expr,
    end: Expr,
    product: bool,
) -> Result<Option<Expr>, Error> {
    let Some(g) = read(ctx, lambda)? else {
        return Ok(None);
    };
    let one_expr = int(ctx, 1)?;
    let count = ctx.add(sub(ctx, end, start)?, one_expr)?;
    // Form the normalized nonzero ratio, rather than symbolically
    // evaluating a power at a parameter that might not yet be integral.
    let ratio = ctx.rational(g.ratio.clone())?;
    let first = ctx.multiply(
        ctx.rational(g.coefficient.clone())?,
        ctx.power(ratio, start)?,
    )?;
    let result = if product {
        if g.coefficient.is_zero() {
            int(ctx, 0)?
        } else if g.ratio == one() {
            ctx.power(first, count)?
        } else {
            let triangular = div(
                ctx,
                ctx.multiply(count, sub(ctx, count, one_expr)?)?,
                int(ctx, 2)?,
            )?;
            ctx.multiply(ctx.power(first, count)?, ctx.power(ratio, triangular)?)?
        }
    } else if g.ratio == one() {
        ctx.multiply(first, count)?
    } else {
        let power = ctx.power(ratio, count)?;
        ctx.multiply(
            first,
            div(ctx, sub(ctx, one_expr, power)?, sub(ctx, one_expr, ratio)?)?,
        )?
    };
    Ok(Some(result))
}

pub(super) fn infinite(
    ctx: &Ctx<'_>,
    lambda: Expr,
    bound: Expr,
    reverse: bool,
    product: bool,
    problem: Expr,
) -> Result<Option<Expr>, Error> {
    let NodeView::Integer(n) = ctx.view(bound)? else {
        return Ok(None);
    };
    let Some(n) = n.to_i64().filter(|n| n.unsigned_abs() <= 4096) else {
        return Ok(None);
    };
    let side = if reverse && n <= 0 {
        -1
    } else if !reverse && n >= 0 {
        1
    } else {
        0
    };
    let Some(g) = read_side(ctx, lambda, side)? else {
        return Ok(None);
    };
    let run = ctx.run();
    let first = g.coefficient.multiply(&g.ratio.power(n, run)?, run)?;
    let ratio = if reverse {
        g.ratio.reciprocal()?
    } else {
        g.ratio
    };
    let magnitude = ratio.abs().subtract(&one(), run)?.signum();
    let zero_expr = int(ctx, 0)?;
    if first.is_zero() {
        return Ok(Some(zero_expr));
    }
    if product {
        if magnitude < 0 || (ratio == one() && first.abs().subtract(&one(), run)?.signum() < 0) {
            return Ok(Some(zero_expr));
        }
        if ratio == one() && first == one() {
            return int(ctx, 1).map(Some);
        }
        if ratio == one() && first == one().negate() {
            return oscillation(ctx, problem, int(ctx, -1)?, int(ctx, 1)?).map(Some);
        }
        return Ok(None);
    }
    if magnitude < 0 {
        return ctx
            .rational(first.divide(&one().subtract(&ratio, run)?, run)?)
            .map(Some);
    }
    if ratio.signum() > 0 {
        let infinity = if first.signum() > 0 {
            B::Infinity
        } else {
            B::NegativeInfinity
        };
        return ctx.construct_builtin(infinity, &[]).map(Some);
    }
    if ratio == one().negate() {
        let first = ctx.rational(first.clone())?;
        let (low, high) = if rational(ctx, first)?.is_some_and(|q| q.signum() < 0) {
            (first, zero_expr)
        } else {
            (zero_expr, first)
        };
        return oscillation(ctx, problem, low, high).map(Some);
    }
    // The two partial-sum subsequences tend to opposite infinities.
    let low = ctx.construct_builtin(B::NegativeInfinity, &[])?;
    let high = ctx.construct_builtin(B::Infinity, &[])?;
    oscillation(ctx, problem, low, high).map(Some)
}

/// The exact initial terms and ratios of a proved sum of progressions on a tail.
pub(super) fn tail(
    ctx: &Ctx<'_>,
    lambda: Expr,
    start: Expr,
    reverse: bool,
) -> Result<Option<Vec<(Rational, Rational)>>, Error> {
    let NodeView::Integer(n) = ctx.view(start)? else {
        return Ok(None);
    };
    let Some(n) = n.to_i64().filter(|n| n.unsigned_abs() <= 4096) else {
        return Ok(None);
    };
    let NodeView::Lambda { arity: 1, body } = ctx.view(lambda)? else {
        return Ok(None);
    };
    let side = if reverse && n <= 0 {
        -1
    } else if !reverse && n >= 0 {
        1
    } else {
        0
    };
    let terms = match ctx.view(body)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() => arguments,
        _ => std::slice::from_ref(&body),
    };
    let mut tails = Vec::new();
    for &e in terms {
        let Some(g) = term(ctx, e, side)? else {
            return Ok(None);
        };
        if g.coefficient.is_zero() {
            continue;
        }
        let ratio = if reverse {
            g.ratio.reciprocal()?
        } else {
            g.ratio.clone()
        };
        if ratio.abs() >= one() {
            return Ok(None);
        }
        let first = g
            .coefficient
            .multiply(&g.ratio.power(n, ctx.run())?, ctx.run())?;
        tails.push((first, ratio));
    }
    Ok(Some(tails))
}

pub(super) fn two_sided(
    ctx: &Ctx<'_>,
    lambda: Expr,
    product: bool,
    problem: Expr,
) -> Result<Option<Expr>, Error> {
    // [0,∞) and (-∞,-1] are disjoint. Do not pair positive and negative
    // indices as a principal value, even if their first terms cancel.
    let Some(right) = infinite(ctx, lambda, int(ctx, 0)?, false, product, problem)? else {
        return Ok(None);
    };
    let Some(left) = infinite(ctx, lambda, int(ctx, -1)?, true, product, problem)? else {
        return Ok(None);
    };
    if rational(ctx, right)?.is_some() && rational(ctx, left)?.is_some() {
        return super::combine(ctx, left, right, product).map(Some);
    }
    if !product {
        let direction = |e| match ctx.view(e) {
            Ok(NodeView::Call { function, .. }) if function == B::Infinity.id() => 1,
            Ok(NodeView::Call { function, .. }) if function == B::NegativeInfinity.id() => -1,
            _ => 0,
        };
        let (l, r) = (direction(left), direction(right));
        if (l != 0 && (l == r || rational(ctx, right)?.is_some()))
            || (r != 0 && rational(ctx, left)?.is_some())
        {
            return Ok(Some(if l != 0 { left } else { right }));
        }
    }
    // A divergent tail is not interchangeable with a statement about
    // the range of all two-sided partial sums. Preserve the whole problem.
    Ok(None)
}

pub(super) fn oscillation(
    ctx: &Ctx<'_>,
    problem: Expr,
    low: Expr,
    high: Expr,
) -> Result<Expr, Error> {
    let registry = ctx.registry();
    let bounds = ctx.construct(
        registry
            .function(crate::OSCILLATION_BOUNDS)
            .expect("registered evidence"),
        &[low, high],
    )?;
    ctx.construct(
        registry
            .function(crate::NO_LIMIT)
            .expect("registered outcome"),
        &[problem, bounds],
    )
}
