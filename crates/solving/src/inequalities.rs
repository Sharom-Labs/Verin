//! Restrict an existing one-real-parameter family by a polynomial sign
//! chart. A cell is either one root or an open interval between consecutive
//! roots. Samples decide signs only after every possible zero is isolated.
use std::{cmp::Ordering, collections::HashMap};

use verin_checking::checkers::roots::minimal::area;
use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, NodeView, Rational, SymbolOptions, Truth,
    Value,
};

use crate::{build, domain, polynomial, value};

struct Constraint {
    test: Expr,
    roots: Vec<Expr>,
    includes_zeros: bool,
}

type RationalRange = (Rational, Rational);
type Bounds = HashMap<(Expr, u64), Option<RationalRange>>;

fn bounds(
    ctx: &Ctx<'_>,
    cache: &mut Bounds,
    cut: Expr,
    bits: u64,
) -> Result<Option<RationalRange>, Error> {
    if let Some(q) = build::rational_value(ctx, cut)? {
        return Ok(Some((q.clone(), q)));
    }
    if let Some(old) = cache.get(&(cut, bits)) {
        return Ok(old.clone());
    }
    let result = match area(ctx, cut, bits) {
        Ok(b) => b.map(|b| (b.real_lower, b.real_upper)),
        Err(error) if matches!(error.kind, ErrorKind::PrecisionNotReached) => None,
        Err(error) => return Err(error),
    };
    cache.insert((cut, bits), result.clone());
    Ok(result)
}

/// Order two canonical real roots and leave a rational strictly between
/// them. This is an exact comparison by disjoint certified enclosures;
/// a precision limit leaves the sign chart unsolved.
fn separate(
    ctx: &Ctx<'_>,
    cache: &mut Bounds,
    a: Expr,
    b: Expr,
) -> Result<Option<(Ordering, Option<RationalRange>)>, Error> {
    if a == b {
        return Ok(Some((Ordering::Equal, None)));
    }
    for bits in [32, 64, 128, 256, 512, 1024, 2048, 4096] {
        ctx.check()?;
        let (Some((lo, hi)), Some((bottom, top))) =
            (bounds(ctx, cache, a, bits)?, bounds(ctx, cache, b, bits)?)
        else {
            continue;
        };
        let (ordering, left, right) = if hi < bottom {
            (Ordering::Less, hi, bottom)
        } else if top < lo {
            (Ordering::Greater, top, lo)
        } else {
            continue;
        };
        return Ok(Some((ordering, Some((left, right)))));
    }
    Ok(None)
}

fn cuts(
    ctx: &Ctx<'_>,
    test: Expr,
    x: Expr,
    points: &mut Vec<Expr>,
    constraints: &mut Vec<Constraint>,
    cache: &mut Bounds,
) -> Result<bool, Error> {
    if let Some(parts) = build::builtin_arguments(ctx, test, F::And)? {
        for &part in parts {
            if !cuts(ctx, part, x, points, constraints, cache)? {
                return Ok(false);
            }
        }
        return Ok(true);
    }
    let NodeView::Call {
        function,
        arguments: [l, r],
    } = ctx.view(test)?
    else {
        return Ok(false);
    };
    if ![
        F::Less,
        F::LessOrEqual,
        F::Greater,
        F::GreaterOrEqual,
        F::NotEqual,
        F::Equal,
    ]
    .iter()
    .any(|f| f.id() == function)
    {
        return Ok(false);
    }
    let difference = build::subtract(ctx, *l, *r)?;
    if matches!(ctx.view(difference)?, NodeView::Guarded { .. }) {
        return Ok(false);
    }
    let Some(p) = polynomial::read(ctx, difference, &[x])? else {
        return Ok(false);
    };
    if !p.is_rational(ctx)? {
        return Ok(false);
    }
    let roots = match p.total_degree() {
        0 => Vec::new(),
        1 => vec![build::divide(
            ctx,
            build::negate(ctx, p.coefficient(ctx, &[0])?)?,
            p.coefficient(ctx, &[1])?,
        )?],
        _ => match build::operation_list(
            ctx,
            "real_roots",
            &[Value::Expr(difference), Value::Expr(x)],
        ) {
            Ok(roots) => roots,
            Err(error) if error.kind == ErrorKind::PrecisionNotReached => return Ok(false),
            Err(error) => return Err(error),
        },
    };
    for &root in &roots {
        ctx.check()?;
        let (mut lo, mut hi) = (0, points.len());
        while lo < hi {
            let mid = (lo + hi) / 2;
            match separate(ctx, cache, points[mid], root)? {
                Some((Ordering::Less, _)) => lo = mid + 1,
                Some((_, _)) => hi = mid,
                None => return Ok(false),
            }
        }
        if points.get(lo) != Some(&root) {
            points.insert(lo, root);
        }
    }
    constraints.push(Constraint {
        test,
        roots,
        includes_zeros: [F::LessOrEqual, F::GreaterOrEqual, F::Equal]
            .iter()
            .any(|f| f.id() == function),
    });
    Ok(true)
}

pub(crate) fn restrict(
    ctx: &Ctx<'_>,
    element: Expr,
    free: &[Expr],
    test: Expr,
    next: &mut u32,
) -> Result<Option<Expr>, Error> {
    let [x] = free else { return Ok(None) };
    if domain::of(ctx, *x)? != domain::Domain::Reals {
        return Ok(None);
    }
    let mut points = Vec::new();
    let mut constraints = Vec::new();
    let mut cache = Bounds::new();
    if !cuts(ctx, test, *x, &mut points, &mut constraints, &mut cache)? {
        return Ok(None);
    }
    let one = build::integer(ctx, 1)?;
    let mut included = vec![true; 2 * points.len() + 1];
    for i in 0..=points.len() {
        ctx.check()?;
        let t = if points.is_empty() {
            one
        } else if i == 0 {
            let Some((lo, _)) = bounds(ctx, &mut cache, points[0], 32)? else {
                return Ok(None);
            };
            build::subtract(ctx, ctx.rational(lo)?, one)?
        } else if i == points.len() {
            let Some((_, hi)) = bounds(ctx, &mut cache, points[i - 1], 32)? else {
                return Ok(None);
            };
            ctx.add(ctx.rational(hi)?, one)?
        } else {
            let Some((Ordering::Less, Some((lo, hi)))) =
                separate(ctx, &mut cache, points[i - 1], points[i])?
            else {
                return Ok(None);
            };
            let mid = ctx.add(ctx.rational(lo)?, ctx.rational(hi)?)?;
            build::divide(ctx, mid, build::integer(ctx, 2)?)?
        };
        for constraint in &constraints {
            let Some(at) = build::substitute(ctx, constraint.test, &[(*x, t)])? else {
                return Ok(None);
            };
            let holds = match build::decide(ctx, at)? {
                Truth::True => true,
                Truth::False => false,
                _ => return Ok(None),
            };
            included[2 * i] &= holds;
            if let Some(cut) = points.get(i) {
                // If this polynomial vanishes at the endpoint, its exact
                // sign is zero. Otherwise continuity gives the same sign
                // as in the open cell on its left. A different constraint
                // may have introduced the endpoint.
                included[2 * i + 1] &= if constraint.roots.contains(cut) {
                    constraint.includes_zeros
                } else {
                    holds
                };
            }
        }
    }
    let mut sets = vec![];
    let mut i = 0;
    while i < included.len() {
        if !included[i] {
            i += 1;
            continue;
        }
        let start = i;
        while i < included.len() && included[i] {
            i += 1
        }
        let end = i - 1;
        if start == end && start % 2 == 1 {
            let Some(point) = build::substitute(ctx, element, &[(*x, points[start / 2])])? else {
                return Ok(None);
            };
            sets.push(value::finite_set(ctx, &[point])?);
            continue;
        }
        let left = if start == 0 {
            ctx.construct_builtin(F::NegativeInfinity, &[])?
        } else {
            points[(start - 1) / 2]
        };
        let right = if end / 2 == points.len() {
            ctx.construct_builtin(F::Infinity, &[])?
        } else {
            points[end / 2]
        };
        let interval = build::call(
            ctx,
            "Interval",
            &[
                left,
                right,
                build::truth(ctx, start % 2 == 0)?,
                build::truth(ctx, end % 2 == 0)?,
            ],
        )?;
        let variable = ctx.fresh_symbol(
            *next,
            SymbolOptions {
                domain: Some(interval),
                ..Default::default()
            },
        )?;
        *next += 1;
        let Some(body) = build::substitute(ctx, element, &[(*x, variable)])? else {
            return Ok(None);
        };
        sets.push(value::image_set(ctx, body, &[variable])?);
    }
    Ok(Some(value::union(ctx, &sets)?))
}
