//! A rational graph of one free coordinate. The coefficient of the other
//! coordinate can vanish, but the residual there is a nonzero constant:
//! those fibres have no points. On each remaining fibre division gives
//! exactly one point. No root search or branch selection is involved.

use verin_kernel::{Ctx, Error, Expr};

use crate::domain::{self, Domain};
use crate::polynomial::Polynomial;
use crate::value::{self, Case};
use crate::{build, operation::Solver};

pub(crate) fn solve(
    solver: &Solver<'_, '_>,
    polynomial: &Polynomial,
    vars: [Expr; 2],
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    let mut constant = None;
    let mut eliminated = [true, true];
    let mut varying = [false, false];
    for (powers, coefficient) in &polynomial.terms {
        let [a, b] = powers[..] else { return Ok(None) };
        match [a, b] {
            [0, 0] => constant = Some(*coefficient),
            [a, b] => {
                eliminated[0] &= a == 1;
                eliminated[1] &= b == 1;
                varying[0] |= b != 0;
                varying[1] |= a != 0;
                if !eliminated[0] && !eliminated[1] {
                    return Ok(None);
                }
            }
        }
    }
    let Some(constant) = constant else {
        return Ok(None);
    };
    if build::rational_value(ctx, constant)?.is_none_or(|q| q.is_zero()) {
        return Ok(None);
    }
    // Try the first coordinate as the parameter, then swap if needed.
    for keep in [0, 1] {
        let lift = 1 - keep;
        if !eliminated[lift] || !varying[lift] {
            continue;
        }
        match (domain::of(ctx, vars[keep])?, domain::of(ctx, vars[lift])?) {
            (Domain::Complexes | Domain::Reals, Domain::Complexes)
            | (Domain::Reals, Domain::Reals) => {}
            _ => continue,
        }
        if !polynomial.is_rational(ctx)? {
            return Ok(None);
        }
        return graph(ctx, polynomial, vars, keep, constant).map(Some);
    }
    Ok(None)
}

fn graph(
    ctx: &Ctx<'_>,
    p: &Polynomial,
    vars: [Expr; 2],
    keep: usize,
    constant: Expr,
) -> Result<Vec<Case>, Error> {
    let parameter = vars[keep];
    let mut terms = Vec::new();
    for (powers, coefficient) in &p.terms {
        if powers[1 - keep] == 0 {
            continue;
        }
        let power = build::integer(ctx, i64::from(powers[keep]))?;
        terms.push(build::multiply(
            ctx,
            &[*coefficient, ctx.power(parameter, power)?],
        )?);
    }
    let pivot = build::add(ctx, &terms)?;
    let zero = build::integer(ctx, 0)?;
    let restriction = build::not_equal(ctx, pivot, zero)?;
    let coordinate = build::divide(ctx, build::negate(ctx, constant)?, pivot)?;
    let mut coordinates = vars;
    coordinates[1 - keep] = coordinate;
    let element = build::tuple(ctx, &coordinates)?;
    value::always(
        ctx,
        value::image_set_where(ctx, element, &[parameter], Some(restriction))?,
    )
}
