//! Exact instances of the integer-order Bessel J identities. The claims
//! are matched from the result's Bessel atom, not by running the proposer.

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, FactBits, FunctionId, Integer, NodeView,
};

pub(super) fn identity(ctx: &Ctx<'_>, input: Expr, output: Expr) -> Result<bool, Error> {
    let Some(id) = ctx.registry().function("bessel_j") else {
        return Ok(false);
    };
    let integer = |n| ctx.integer(Integer::from_i64(n));
    let Some(input_args) = args(ctx, input, id)? else {
        let Some(&[a, b]) = args(ctx, input, B::Add.id())? else {
            return Ok(false);
        };
        let mut calls = [None; 2];
        for (entry, term) in calls.iter_mut().zip([a, b]) {
            *entry = if let Some(&[n, x]) = args(ctx, term, id)? {
                Some((n, x, true))
            } else if let Some(&[first, second]) = args(ctx, term, B::Multiply.id())? {
                let mut found = None;
                for (value, scale) in [(first, second), (second, first)] {
                    if let Some(&[n, x]) = args(ctx, value, id)?
                        && x == scale
                    {
                        found = Some((n, x, false));
                    }
                }
                found
            } else {
                None
            };
        }
        let [Some((i, x, divided)), Some((j, y, divided2))] = calls else {
            return Ok(false);
        };
        if x != y || divided != divided2 {
            return Ok(false);
        }
        let f = ctx.facts(x)?;
        if !f.is_finite_scalar()
            || (divided && !f.bits.contains(FactBits::NONZERO | FactBits::POSITIVE))
        {
            return Ok(false);
        }
        let (Some(i), Some(j)) = (literal(ctx, i)?, literal(ctx, j)?) else {
            return Ok(false);
        };
        let lo = i.min(j);
        if lo < 0 || lo.checked_add(2) != Some(i.max(j)) {
            return Ok(false);
        }
        let n = lo + 1;
        let Some(k) = n.checked_mul(2) else {
            return Ok(false);
        };
        let atom = ctx.construct(id, &[integer(n)?, x])?;
        return Ok(output
            == if divided {
                ctx.construct_builtin(
                    B::Multiply,
                    &[integer(k)?, atom, ctx.power(x, integer(-1)?)?],
                )?
            } else {
                ctx.multiply(integer(k)?, atom)?
            });
    };
    let &[order, x] = input_args else {
        return Ok(false);
    };
    let Some(n) = literal(ctx, order)? else {
        return Ok(false);
    };
    if !ctx.facts(x)?.is_finite_scalar() {
        return Ok(false);
    }
    let atom = if n % 2 == 0 {
        output
    } else {
        let Some(&[a, b]) = args(ctx, output, B::Multiply.id())? else {
            return Ok(false);
        };
        if literal(ctx, a)? == Some(-1) {
            b
        } else if literal(ctx, b)? == Some(-1) {
            a
        } else {
            return Ok(false);
        }
    };
    let Some(&[order2, y]) = args(ctx, atom, id)? else {
        return Ok(false);
    };
    let m = literal(ctx, order2)?;
    Ok(
        (x == y && n.checked_neg().is_some_and(|opposite| m == Some(opposite)))
            || (order == order2 && x == ctx.multiply(integer(-1)?, y)?),
    )
}

fn literal(ctx: &Ctx<'_>, e: Expr) -> Result<Option<i64>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(n) => n.to_i64(),
        _ => None,
    })
}

fn args<'w>(ctx: &Ctx<'w>, e: Expr, id: FunctionId) -> Result<Option<&'w [Expr]>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == id => Some(arguments),
        _ => None,
    })
}
