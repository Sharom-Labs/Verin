//! Integer sums of principal logs of real expressions. Exponentiating
//! gives a necessary polynomial equation, not an equivalence: the logs
//! can add to a nonzero multiple of 2πi. Check their phases at each root.

use crate::{
    build,
    operation::Solver,
    polynomial, univariate,
    value::{self, Case},
};
use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, NodeView, StandardDomain, Truth,
};

pub(crate) fn solve(
    solver: &Solver<'_, '_>,
    form: Expr,
    x: Expr,
    depth: u32,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    let Some(terms) = build::builtin_arguments(ctx, form, F::Add)? else {
        return Ok(None);
    };
    if terms.len() > 8 {
        return Ok(None);
    }
    let minus_one = build::integer(ctx, -1)?;
    let mut logs = Vec::with_capacity(terms.len());
    let mut sides = [Vec::new(), Vec::new()];
    for &term in terms {
        let (negative, log) = match build::builtin_arguments(ctx, term, F::Multiply)? {
            Some(&[a, b]) if a == minus_one => (true, b),
            Some(&[a, b]) if b == minus_one => (true, a),
            _ => (false, term),
        };
        let Some(&[arg]) = build::builtin_arguments(ctx, log, F::Log)? else {
            return Ok(None);
        };
        let argument = match polynomial::read(ctx, arg, &[x]) {
            Ok(Some(argument)) => argument,
            Ok(None)
            | Err(Error {
                kind: ErrorKind::NotPolynomial,
                ..
            }) => return Ok(None),
            Err(error) => return Err(error),
        };
        if !ctx
            .facts(arg)?
            .domain
            .standard
            .contains(StandardDomain::REALS)
            || !argument.is_rational(ctx)?
        {
            return Ok(None);
        }
        logs.push((negative, arg));
        sides[usize::from(negative)].push(arg);
    }
    let product = |factors: &[Expr]| match factors {
        [] => build::integer(ctx, 1),
        [factor] => Ok(*factor),
        _ => build::multiply(ctx, factors),
    };
    let form = build::subtract(ctx, product(&sides[0])?, product(&sides[1])?)?;
    if !build::mentions(ctx, form, &[x])? {
        return Ok(None);
    }
    let Some(poly) = polynomial::read(ctx, form, &[x])? else {
        return Ok(None);
    };
    let cases = univariate::solve(solver, &[form], &[poly], x, depth)?;
    let mut result = Vec::with_capacity(cases.len());
    for case in cases {
        let Some(points) = value::finite_members(ctx, case.set)? else {
            return Ok(None);
        };
        let mut kept = Vec::new();
        for point in points {
            match admissible(ctx, &logs, x, point)? {
                Some(true) => kept.push(point),
                Some(false) => {}
                None => return Ok(None),
            }
        }
        result.push(Case {
            condition: case.condition,
            set: value::finite_set(ctx, &kept)?,
        });
    }
    Ok(Some(result))
}

fn admissible(
    ctx: &Ctx<'_>,
    logs: &[(bool, Expr)],
    x: Expr,
    point: Expr,
) -> Result<Option<bool>, Error> {
    let zero = build::integer(ctx, 0)?;
    let mut phase = 0;
    for &(negative, arg) in logs {
        let Some(arg) = build::substitute(ctx, arg, &[(x, point)])? else {
            return Ok(Some(false));
        };
        if matches!(ctx.view(arg)?, NodeView::Guarded { .. }) {
            return Ok(None);
        }
        if has_order(ctx, F::Greater, arg, zero)? {
            continue;
        }
        if has_order(ctx, F::Less, arg, zero)? {
            phase += if negative { -1 } else { 1 };
        } else if build::decide(ctx, build::equal(ctx, arg, zero)?)? == Truth::True {
            return Ok(Some(false));
        } else {
            return Ok(None);
        }
    }
    Ok(Some(phase == 0))
}

fn has_order(ctx: &Ctx<'_>, order: F, arg: Expr, zero: Expr) -> Result<bool, Error> {
    let test = ctx.construct_builtin(order, &[arg, zero])?;
    match build::qualification(ctx, &[test])? {
        Some(remaining) => build::is_builtin(ctx, remaining, F::True),
        None => Ok(false),
    }
}
