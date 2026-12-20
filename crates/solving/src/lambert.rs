//! On the reals, `w*exp(w)` decreases from 0 (not attained) to -1/e on
//! (-infinity,-1] and increases from -1/e to infinity on [-1,infinity).

use std::cmp::Ordering;

use verin_checking::checkers::roots::minimal::area;
use verin_kernel::{BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, Truth};

use crate::build;
use crate::domain::{self, Domain};
use crate::operation::Solver;
use crate::value::{self, Case};

pub(crate) fn solve(
    solver: &Solver<'_, '_>,
    form: Expr,
    x: Expr,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    if ctx.registry().function("lambert_w").is_none() || domain::of(ctx, x)? != Domain::Reals {
        return Ok(None);
    }
    let mut other = Vec::new();
    let mut coefficient = None;
    let terms = build::builtin_arguments(ctx, form, F::Add)?.unwrap_or(std::slice::from_ref(&form));
    for &term in terms {
        if !build::mentions(ctx, term, &[x])? {
            other.push(term);
            continue;
        }
        if coefficient.is_some() {
            return Ok(None);
        }
        coefficient = product_coefficient(ctx, term, x)?;
        if coefficient.is_none() {
            return Ok(None);
        }
    }
    let Some(coefficient) = coefficient else {
        return Ok(None);
    };
    let z = build::divide(
        ctx,
        build::negate(ctx, build::add(ctx, &other)?)?,
        coefficient,
    )?;
    let real = ctx.construct_builtin(F::Element, &[z, build::call(ctx, "Reals", &[])?])?;
    let reality = build::decide(ctx, real)?;
    if reality == Truth::False {
        return value::always(ctx, value::empty_set(ctx)?).map(Some);
    }
    let zero = build::integer(ctx, 0)?;
    let minus_one = build::integer(ctx, -1)?;
    let e = build::call(ctx, "E", &[])?;
    let minimum = build::divide(ctx, minus_one, e)?;
    let against_zero = order(ctx, z, zero)?;
    let against_min = if matches!(against_zero, Some(Ordering::Equal | Ordering::Greater)) {
        Some(Ordering::Greater)
    } else {
        order(ctx, z, minimum)?
    };
    let cmp = |op, rhs, known| match known {
        Some(o) => build::truth(
            ctx,
            match op {
                F::Less => o == Ordering::Less,
                F::Equal => o == Ordering::Equal,
                F::Greater => o == Ordering::Greater,
                F::GreaterOrEqual => o != Ordering::Less,
                _ => unreachable!(),
            },
        ),
        None => ctx.construct_builtin(op, &[z, rhs]),
    };
    let below = cmp(F::Less, minimum, against_min)?;
    let at_min = cmp(F::Equal, minimum, against_min)?;
    let above_min = cmp(F::Greater, minimum, against_min)?;
    let negative = cmp(F::Less, zero, against_zero)?;
    let nonnegative = cmp(F::GreaterOrEqual, zero, against_zero)?;
    let mut cases = Vec::new();
    let branches = |indices: &[Expr]| {
        let roots = indices
            .iter()
            .map(|&k| build::call(ctx, "lambert_w", &[z, k]))
            .collect::<Result<Vec<_>, _>>()?;
        value::finite_set(ctx, &roots)
    };
    for (tests, indices, at_branch_point) in [
        ([real, below, build::truth(ctx, true)?], &[][..], false),
        ([real, at_min, build::truth(ctx, true)?], &[][..], true),
        ([real, above_min, negative], &[zero, minus_one][..], false),
        (
            [real, nonnegative, build::truth(ctx, true)?],
            &[zero][..],
            false,
        ),
    ] {
        if let Some(condition) = build::conjunction(ctx, &tests)? {
            let set = if at_branch_point {
                value::finite_set(ctx, &[minus_one])?
            } else {
                branches(indices)?
            };
            cases.push(Case { condition, set });
        }
    }
    if reality != Truth::True {
        cases.push(Case {
            condition: ctx.construct_builtin(F::Not, &[real])?,
            set: value::empty_set(ctx)?,
        });
    }
    Ok(Some(cases))
}

/// Looks for `c*x*exp(x)`, allowing a nonzero exact rational scale `c`.
fn product_coefficient(ctx: &Ctx<'_>, term: Expr, x: Expr) -> Result<Option<Expr>, Error> {
    let Some(factors) = build::builtin_arguments(ctx, term, F::Multiply)? else {
        return Ok(None);
    };
    let mut scale = None;
    let mut plain = false;
    let mut exponential = false;
    for &factor in factors {
        if factor == x && !plain {
            plain = true;
        } else if !exponential && build::builtin_arguments(ctx, factor, F::Exp)? == Some(&[x][..]) {
            exponential = true;
        } else if scale.is_none()
            && build::rational_value(ctx, factor)?.is_some_and(|n| n.signum() != 0)
        {
            scale = Some(factor);
        } else {
            return Ok(None);
        }
    }
    if plain && exponential {
        Ok(Some(match scale {
            Some(c) => c,
            None => build::integer(ctx, 1)?,
        }))
    } else {
        Ok(None)
    }
}

/// Strict order from disjoint guaranteed enclosures, never equality by proximity.
fn order(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Option<Ordering>, Error> {
    if a == b {
        return Ok(Some(Ordering::Equal));
    }
    for (f, o) in [
        (F::Less, Ordering::Less),
        (F::Greater, Ordering::Greater),
        (F::Equal, Ordering::Equal),
    ] {
        if build::decide(ctx, ctx.construct_builtin(f, &[a, b])?)? == Truth::True {
            return Ok(Some(o));
        }
    }
    for bits in [32, 64, 128, 256, 512, 1024] {
        ctx.check()?;
        let bounds = |e| match area(ctx, e, bits) {
            Err(e) if e.kind == ErrorKind::PrecisionNotReached => Ok(None),
            other => other,
        };
        let (Some(a), Some(b)) = (bounds(a)?, bounds(b)?) else {
            break;
        };
        if a.real_upper < b.real_lower {
            return Ok(Some(Ordering::Less));
        }
        if b.real_upper < a.real_lower {
            return Ok(Some(Ordering::Greater));
        }
    }
    Ok(None)
}
