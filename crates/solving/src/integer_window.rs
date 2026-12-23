//! Restrict a single integer parameter by a small, proved affine window.
//! For a real affine test `a*n+b ≤ 0` or `< 0`, a positive value at a
//! point excludes that point and the entire tail in the increasing direction.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, ErrorKind, Expr};

use crate::{build, polynomial, value};

// Limit work without clipping solutions. A tail not proved excluded inside
// this radius leaves the original family unsolved.
const RADII: [i64; 8] = [0, 1, 2, 4, 8, 16, 32, 64];

pub(crate) fn restrict(
    ctx: &Ctx<'_>,
    element: Expr,
    n: Expr,
    test: Expr,
) -> Result<Option<Expr>, Error> {
    let parts = build::builtin_arguments(ctx, test, F::And)?.unwrap_or(std::slice::from_ref(&test));
    let zero = build::integer(ctx, 0)?;
    let (mut below, mut above) = (None::<i64>, None::<i64>);
    for &part in parts {
        ctx.check()?;
        let forward = build::builtin_arguments(ctx, part, F::Less)?.or(build::builtin_arguments(
            ctx,
            part,
            F::LessOrEqual,
        )?);
        let reverse = build::builtin_arguments(ctx, part, F::Greater)?
            .or(build::builtin_arguments(ctx, part, F::GreaterOrEqual)?);
        let difference = match (forward, reverse) {
            (Some(&[left, right]), _) | (_, Some(&[right, left])) => {
                build::subtract(ctx, left, right)?
            }
            _ => continue,
        };
        let p = match polynomial::read(ctx, difference, &[n]) {
            Ok(Some(p)) if p.total_degree() == 1 => p,
            Ok(_)
            | Err(Error {
                kind: ErrorKind::NotPolynomial,
                ..
            }) => continue,
            Err(error) => return Err(error),
        };
        let a = p.coefficient(ctx, &[1])?;
        let b = p.coefficient(ctx, &[0])?;
        // Prove the comparison is genuinely real before using monotonicity.
        // A real slope alone is not enough when the offset could be complex.
        use verin_kernel::StandardDomain as D;
        if !ctx.facts(a)?.domain.standard.contains(D::REALS)
            || !ctx.facts(b)?.domain.standard.contains(D::REALS)
        {
            continue;
        }
        let (direction, bound, tighter): (_, _, fn(i64, i64) -> i64) = if positive(ctx, a, zero)? {
            (1, &mut above, i64::min)
        } else if positive(ctx, build::negate(ctx, a)?, zero)? {
            (-1, &mut below, i64::max)
        } else {
            continue;
        };
        for r in RADII {
            let k = direction * r;
            let affine = build::add(
                ctx,
                &[build::multiply(ctx, &[a, build::integer(ctx, k)?])?, b],
            )?;
            if positive(ctx, affine, zero)? {
                *bound = Some(bound.map_or(k, |old| tighter(k, old)));
                break;
            }
        }
    }
    let (Some(below), Some(above)) = (below, above) else {
        return Ok(None);
    };
    let mut points = Vec::new();
    for k in (below + 1)..above {
        ctx.check()?;
        let pair = [(n, build::integer(ctx, k)?)];
        let Some(at) = build::substitute(ctx, test, &pair)? else {
            continue;
        };
        let Some(keep) = build::qualification(ctx, &[at])? else {
            continue;
        };
        if !build::is_builtin(ctx, keep, F::True)? {
            return Ok(None);
        }
        let Some(point) = build::substitute(ctx, element, &pair)? else {
            continue;
        };
        points.push(point);
    }
    value::finite_set(ctx, &points).map(Some)
}

fn positive(ctx: &Ctx<'_>, e: Expr, zero: Expr) -> Result<bool, Error> {
    let test = ctx.construct_builtin(F::Greater, &[e, zero])?;
    match build::qualification(ctx, &[test])? {
        Some(remaining) => build::is_builtin(ctx, remaining, F::True),
        None => Ok(false),
    }
}
