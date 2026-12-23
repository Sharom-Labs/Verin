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
    depth: u32,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    if ctx.registry().function("lambert_w").is_none() || domain::of(ctx, x)? != Domain::Reals {
        return Ok(None);
    }
    let mut other = Vec::new();
    let mut product = None;
    let one = build::integer(ctx, 1)?;
    let terms = build::builtin_arguments(ctx, form, F::Add)?.unwrap_or(std::slice::from_ref(&form));
    for &term in terms {
        if !build::mentions(ctx, term, &[x])? {
            other.push(term);
            continue;
        }
        if product.is_some() {
            return Ok(None);
        }
        product = composed_product(ctx, term, x)?;
        if product.is_none() {
            return Ok(None);
        }
    }
    let Some((kernel, scale, coefficient)) = product else {
        return Ok(None);
    };
    let target = build::negate(ctx, build::add(ctx, &other)?)?;
    let z = build::divide(ctx, build::multiply(ctx, &[scale, target])?, coefficient)?;
    if kernel != x || scale != one {
        return positive_preimages(solver, kernel, scale, z, x, depth);
    }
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

/// Match `c*h*exp(k*h)` with nonzero rational scales and a rational
/// polynomial `h`. Matching the kernel exactly avoids cancellations that
/// could erase a restriction on `x`.
fn composed_product(
    ctx: &Ctx<'_>,
    term: Expr,
    x: Expr,
) -> Result<Option<(Expr, Expr, Expr)>, Error> {
    let Some(factors) = build::builtin_arguments(ctx, term, F::Multiply)? else {
        return Ok(None);
    };
    let mut h = None;
    let mut u = None;
    let mut scales = Vec::new();
    for &factor in factors {
        if build::rational_value(ctx, factor)?.is_some_and(|q| q.signum() != 0) {
            scales.push(factor);
        } else if let Some(&[argument]) = build::builtin_arguments(ctx, factor, F::Exp)? {
            if u.replace(argument).is_some() {
                return Ok(None);
            }
        } else if h.replace(factor).is_some() {
            return Ok(None);
        }
    }
    let (Some(h), Some(u)) = (h, u) else {
        return Ok(None);
    };
    let Some(p) = crate::polynomial::read(ctx, h, &[x])? else {
        return Ok(None);
    };
    if !(1..=2).contains(&p.total_degree()) || !p.is_rational(ctx)? {
        return Ok(None);
    }
    let k = if u == h {
        build::integer(ctx, 1)?
    } else if let Some(&[a, b]) = build::builtin_arguments(ctx, u, F::Multiply)? {
        if a == h {
            b
        } else if b == h {
            a
        } else {
            return Ok(None);
        }
    } else {
        return Ok(None);
    };
    if !build::rational_value(ctx, k)?.is_some_and(|q| q.signum() != 0) {
        return Ok(None);
    }
    Ok(Some((h, k, build::multiply(ctx, &scales)?)))
}

/// For a proved positive right side there is exactly one real `w`.
/// Solve `h(x) = w/k` using the real principal branch.
fn positive_preimages(
    solver: &Solver<'_, '_>,
    kernel: Expr,
    scale: Expr,
    z: Expr,
    x: Expr,
    depth: u32,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    let Some(z_value) = build::rational_value(ctx, z)? else {
        return Ok(None);
    };
    if z_value.signum() <= 0 {
        return Ok(None);
    }
    let zero = build::integer(ctx, 0)?;
    let w = build::call(ctx, "lambert_w", &[z, zero])?;
    let target = build::divide(ctx, w, scale)?;
    let equation = build::subtract(ctx, kernel, target)?;
    let cases = solver.solve(&[equation], &[x], depth + 1)?;
    let [case] = cases.as_slice() else {
        return Ok(None);
    };
    if !build::is_builtin(ctx, case.condition, F::True)?
        || value::finite_members(ctx, case.set)?.is_none()
    {
        return Ok(None);
    }
    Ok(Some(cases))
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
