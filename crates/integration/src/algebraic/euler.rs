//! Along a real conic y²=Q(x), lines through a finite point or through
//! a point at infinity turn y and x into rational functions of the
//! slope/intercept. No rational affine point is required.

use verin_kernel::{BuiltinFunction as B, Error, Expr, NodeView, Truth};
use verin_rewriting::decide_condition;

use crate::build::Builder;

use super::Chart;

pub(super) fn chart(
    b: &Builder<'_, '_>,
    base: Expr,
    t: Expr,
    [a, h, c]: [Expr; 3],
    discriminant: Expr,
    extended: bool,
) -> Result<Option<Chart>, Error> {
    let ctx = b.ctx;
    let zero = b.integer(0)?;
    let two = b.integer(2)?;
    let sq = |x| ctx.power(x, two);
    let sub = |x, y| b.add(&[x, ctx.multiply(b.integer(-1)?, y)?]);
    let true_for = |head, expression| -> Result<bool, Error> {
        Ok(
            decide_condition(ctx, ctx.construct_builtin(head, &[expression, zero])?)?
                .where_defined(crate::DOMAIN_IS_ATTACHED)
                == Truth::True,
        )
    };
    let through = |p, s| -> Result<Chart, Error> {
        // Q(p+z) = s² + h₁ z + a z²; y = s + t z.
        let h1 = b.add(&[h, b.multiply(&[two, a, p])?])?;
        let z = b.divide(sub(h1, b.multiply(&[two, s, t])?)?, sub(sq(t)?, a)?)?;
        let inverse = b.add(&[p, z])?;
        let root = b.add(&[s, ctx.multiply(t, z)?])?;
        let at = b.divide(
            b.add(&[h1, ctx.multiply(a, sub(b.variable, p)?)?])?,
            b.add(&[b.square_root(base)?, s])?,
        )?;
        Ok(Chart {
            variable: t,
            at,
            inverse,
            root,
            degenerate: None,
        })
    };
    // Preserve the cheap original path when an exact rational point
    // is available. Its pullback stays over the rational field.
    if !extended {
        for point in [0, 1, -1, 2, -2, 3, -3] {
            let p = b.integer(point)?;
            let q = b.polynomial_at(&[c, h, a], p)?;
            let s = b.square_root(q)?;
            if matches!(ctx.view(s)?, NodeView::Integer(_) | NodeView::Rational(_)) {
                return through(p, s).map(Some);
            }
        }
        return Ok(None);
    }
    if !true_for(B::NotEqual, discriminant)? {
        return Ok(None);
    }
    if true_for(B::Greater, a)? {
        // The conic meets infinity at slopes ±sqrt(a). The line with
        // slope sqrt(a) has intercept t; its other intersection yields
        // (2 sqrt(a) t - h) x = c - t².
        let s = b.square_root(a)?;
        let inverse = b.divide(sub(c, sq(t)?)?, sub(b.multiply(&[two, s, t])?, h)?)?;
        let root = b.add(&[ctx.multiply(s, inverse)?, t])?;
        let at = sub(b.square_root(base)?, ctx.multiply(s, b.variable)?)?;
        return Ok(Some(Chart {
            variable: t,
            at,
            inverse,
            root,
            degenerate: None,
        }));
    }
    if true_for(B::Greater, c)? {
        return through(zero, b.square_root(c)?).map(Some);
    }
    if true_for(B::Less, a)? && true_for(B::Greater, discriminant)? {
        // For a downward conic the vertex lies strictly above the axis
        // whenever the positive-base region is nonempty.
        let p = b.divide(ctx.multiply(b.integer(-1)?, h)?, ctx.multiply(two, a)?)?;
        let q = b.divide(
            ctx.multiply(b.integer(-1)?, discriminant)?,
            ctx.multiply(b.integer(4)?, a)?,
        )?;
        return through(p, b.square_root(q)?).map(Some);
    }
    Ok(None)
}
