//! Recognize decreasing inverse powers by their exact expression, not by
//! sampling. With t a nonnegative tail index the term is c/(t+a)^p, a>0.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView, Rational};

use super::{geometric::one, rational};

#[doc(hidden)]
pub struct InversePower {
    pub coefficient: Rational,
    pub offset: Rational,
    pub exponent: i64,
}

pub(super) fn read(
    ctx: &Ctx<'_>,
    lambda: Expr,
    start: Expr,
    reverse: bool,
) -> Result<Option<Vec<InversePower>>, Error> {
    let NodeView::Integer(n) = ctx.view(start)? else {
        return Ok(None);
    };
    let start = Rational::from_integer(n.clone());
    let NodeView::Lambda { arity: 1, body } = ctx.view(lambda)? else {
        return Ok(None);
    };
    let terms = match ctx.view(body)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() => arguments,
        _ => std::slice::from_ref(&body),
    };
    let mut result = Vec::new();
    for &term in terms {
        let Some(power) = read_term(ctx, term, &start, reverse)? else {
            return Ok(None);
        };
        result.push(power);
    }
    Ok(Some(result))
}

fn read_term(
    ctx: &Ctx<'_>,
    e: Expr,
    start: &Rational,
    reverse: bool,
) -> Result<Option<InversePower>, Error> {
    let parts = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Multiply.id() => arguments,
        _ => std::slice::from_ref(&e),
    };
    let mut coefficient = one();
    let mut power = None;
    for &part in parts {
        ctx.check()?;
        if let Some(c) = rational(ctx, part)? {
            coefficient = coefficient.multiply(&c, ctx.run())?;
            continue;
        }
        let NodeView::Call {
            function,
            arguments: [base, exponent],
        } = ctx.view(part)?
        else {
            return Ok(None);
        };
        let NodeView::Integer(n) = ctx.view(*exponent)? else {
            return Ok(None);
        };
        let Some(n) = n.to_i64().filter(|n| (-64..0).contains(n)) else {
            return Ok(None);
        };
        if function != B::Power.id() || power.is_some() {
            return Ok(None);
        }
        let Some((constant, slope)) = affine(ctx, *base)? else {
            return Ok(None);
        };
        let first = constant.add(&slope.multiply(start, ctx.run())?, ctx.run())?;
        let step = if reverse { slope.negate() } else { slope };
        if step.is_zero() {
            return Ok(None);
        }
        let a = first.divide(&step, ctx.run())?;
        if a.signum() <= 0 {
            return Ok(None);
        }
        coefficient = coefficient.multiply(&step.power(n, ctx.run())?, ctx.run())?;
        power = Some((a, -n));
    }
    Ok(power.map(|(offset, exponent)| InversePower {
        coefficient,
        offset,
        exponent,
    }))
}

pub(super) fn affine(ctx: &Ctx<'_>, e: Expr) -> Result<Option<(Rational, Rational)>, Error> {
    ctx.check()?;
    if let Some(c) = rational(ctx, e)? {
        return Ok(Some((c, Rational::ZERO)));
    }
    match ctx.view(e)? {
        NodeView::Slot(0) => Ok(Some((Rational::ZERO, one()))),
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() || function == B::Multiply.id() => {
            let add = function == B::Add.id();
            let (mut c, mut s) = (if add { Rational::ZERO } else { one() }, Rational::ZERO);
            for &arg in arguments {
                let Some((a, b)) = affine(ctx, arg)? else {
                    return Ok(None);
                };
                if add {
                    c = c.add(&a, ctx.run())?;
                    s = s.add(&b, ctx.run())?;
                } else {
                    if !s.is_zero() && !b.is_zero() {
                        return Ok(None);
                    }
                    s = s
                        .multiply(&a, ctx.run())?
                        .add(&c.multiply(&b, ctx.run())?, ctx.run())?;
                    c = c.multiply(&a, ctx.run())?;
                }
            }
            Ok(Some((c, s)))
        }
        _ => Ok(None),
    }
}

pub(super) fn harmonic(ctx: &Ctx<'_>, lambda: Expr, start: Expr) -> Result<Option<Expr>, Error> {
    let Some(terms) = read(ctx, lambda, start, false)? else {
        return Ok(None);
    };
    // All positive p=1 terms diverge by comparison with their logarithmic
    // integrals. Higher powers contribute a finite quantity. Mixed signs
    // of the harmonic terms are left to a future cancellation method.
    let mut direction = 0;
    for term in terms.into_iter().filter(|term| term.exponent == 1) {
        let sign = term.coefficient.signum();
        if sign != 0 && direction != 0 && direction != sign {
            return Ok(None);
        }
        if sign != 0 {
            direction = sign;
        }
    }
    match direction {
        1 => ctx.construct_builtin(B::Infinity, &[]).map(Some),
        -1 => ctx.construct_builtin(B::NegativeInfinity, &[]).map(Some),
        _ => Ok(None),
    }
}
