//! Restrict an existing one-real-parameter family by a polynomial sign
//! chart. A cell is either one root or an open interval between consecutive
//! roots. Samples decide signs only after every possible zero is isolated.
use crate::{build, domain, polynomial, value};
use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, NodeView, SymbolOptions, Truth, Value};

fn cuts(ctx: &Ctx<'_>, test: Expr, x: Expr, points: &mut Vec<Expr>) -> Result<bool, Error> {
    if let Some(parts) = build::builtin_arguments(ctx, test, F::And)? {
        for &part in parts {
            if !cuts(ctx, part, x, points)? {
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
    let Some(p) = polynomial::read(ctx, difference, &[x])? else {
        return Ok(false);
    };
    if !p.is_rational(ctx)? {
        return Ok(false);
    }
    if p.total_degree() == 0 {
        return Ok(true);
    }
    let roots = if p.total_degree() == 1 {
        vec![build::divide(
            ctx,
            build::negate(ctx, p.coefficient(ctx, &[0])?)?,
            p.coefficient(ctx, &[1])?,
        )?]
    } else {
        build::operation_list(
            ctx,
            "real_roots",
            &[Value::Expr(difference), Value::Expr(x)],
        )?
    };
    for root in roots {
        ctx.check()?;
        if build::rational_value(ctx, root)?.is_none() {
            return Ok(false);
        }
        let mut i = 0;
        while i < points.len() {
            match build::decide(ctx, ctx.construct_builtin(F::Less, &[points[i], root])?)? {
                Truth::True => i += 1,
                Truth::False => break,
                Truth::Unknown => return Ok(false),
            }
        }
        if points.get(i) != Some(&root) {
            points.insert(i, root)
        }
    }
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
    if !cuts(ctx, test, *x, &mut points)? {
        return Ok(None);
    }
    let one = build::integer(ctx, 1)?;
    let two = build::integer(ctx, 2)?;
    let mut included = Vec::new();
    for i in 0..=2 * points.len() {
        ctx.check()?;
        let t = if i % 2 == 1 {
            points[i / 2]
        } else if points.is_empty() {
            one
        } else if i == 0 {
            build::subtract(ctx, points[0], one)?
        } else if i / 2 == points.len() {
            ctx.add(points[i / 2 - 1], one)?
        } else {
            build::divide(ctx, ctx.add(points[i / 2 - 1], points[i / 2])?, two)?
        };
        let Some(at) = build::substitute(ctx, test, &[(*x, t)])? else {
            return Ok(None);
        };
        match build::decide(ctx, at)? {
            Truth::True => included.push(true),
            Truth::False => included.push(false),
            Truth::Unknown => return Ok(None),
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
