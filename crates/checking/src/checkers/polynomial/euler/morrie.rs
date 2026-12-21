//! Check a closed cosine doubling ladder by telescoping the double-angle
//! identity. Expanding its Euler product would enumerate 2^n modes.

use verin_arithmetic::Rational;
use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView};

use super::reading;

fn angle(ctx: &Ctx<'_>, e: Expr, wave: B) -> Result<Option<Rational>, Error> {
    let NodeView::Call {
        function,
        arguments: &[a],
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if function != wave.id() {
        return Ok(None);
    }
    Ok(match ctx.view(a)? {
        NodeView::Integer(n) => Some(Rational::from_integer(n.clone())),
        NodeView::Rational(q) => Some(q.clone()),
        _ => None,
    })
}

pub(super) fn identity(ctx: &Ctx<'_>, left: Expr, right: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: factors,
    } = ctx.view(left)?
    else {
        return Ok(false);
    };
    if function != B::Multiply.id() || !(2..=16).contains(&factors.len()) {
        return Ok(false);
    }
    let NodeView::Call {
        function,
        arguments: &[a, b, c],
    } = ctx.view(right)?
    else {
        return Ok(false);
    };
    if function != B::Multiply.id() {
        return Ok(false);
    }
    let (mut start, mut end) = (None, None);
    for e in [a, b, c] {
        match ctx.view(e)? {
            NodeView::Rational(q)
                if q.numerator().to_i64() == Some(1)
                    && q.denominator().to_i64() == Some(1 << factors.len()) => {}
            NodeView::Call {
                function,
                arguments,
            } if function == B::Power.id()
                && reading::integer_exponent(ctx, arguments)? == Some(-1) =>
            {
                let Some(value) = angle(ctx, arguments[0], B::Sin)? else {
                    return Ok(false);
                };
                if start.replace(value).is_some() {
                    return Ok(false);
                }
            }
            _ => {
                let Some(value) = angle(ctx, e, B::Sin)? else {
                    return Ok(false);
                };
                if end.replace(value).is_some() {
                    return Ok(false);
                }
            }
        }
    }
    let (Some(mut next), Some(end)) = (start, end) else {
        return Ok(false);
    };
    // A nonzero rational radian angle is not a multiple of π. Dividing
    // by its sine therefore does not remove any points from the domain.
    if next.is_zero() {
        return Ok(false);
    }
    let mut angles = Vec::with_capacity(factors.len());
    for &factor in factors {
        let Some(value) = angle(ctx, factor, B::Cos)? else {
            return Ok(false);
        };
        angles.push(value);
    }
    // Each cos(u) consumes one step of sin(2u) = 2 sin(u) cos(u).
    // Consume every factor so duplicates or gaps cannot pass.
    while !angles.is_empty() {
        let Some(i) = angles.iter().position(|a| *a == next) else {
            return Ok(false);
        };
        angles.swap_remove(i);
        next = next.add(&next, ctx.run())?;
    }
    Ok(next == end)
}
