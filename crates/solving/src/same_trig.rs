//! A trigonometric equality with the same function on both sides needs
//! no principal inverse: solve each of the two periodic argument equations.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, StandardDomain, SymbolOptions};

use crate::{
    build, domain,
    operation::Solver,
    value::{self, Case},
};

pub(crate) fn solve(
    solver: &Solver<'_, '_>,
    form: Expr,
    x: Expr,
    depth: u32,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    let Some(&[left, right]) = build::builtin_arguments(ctx, form, F::Add)? else {
        return Ok(None);
    };
    let (lhs, rhs) = if let Some(argument) = negative_term(ctx, right)? {
        (left, argument)
    } else if let Some(argument) = negative_term(ctx, left)? {
        (right, argument)
    } else {
        return Ok(None);
    };
    let (sine, a, b) = match build::builtin_arguments(ctx, lhs, F::Sin)? {
        Some(&[a]) => (true, a, build::builtin_arguments(ctx, rhs, F::Sin)?),
        _ => {
            let Some(&[a]) = build::builtin_arguments(ctx, lhs, F::Cos)? else {
                return Ok(None);
            };
            (false, a, build::builtin_arguments(ctx, rhs, F::Cos)?)
        }
    };
    let Some(&[b]) = b else { return Ok(None) };
    match domain::of(ctx, x)? {
        domain::Domain::Reals
            if ctx
                .facts(a)?
                .domain
                .standard
                .contains(StandardDomain::REALS)
                && ctx
                    .facts(b)?
                    .domain
                    .standard
                    .contains(StandardDomain::REALS) => {}
        domain::Domain::Complexes => {}
        _ => return Ok(None),
    }
    // Argument subtraction can cancel a pole shared by both sides.
    if !verin_core_functions::generator_guards(ctx, &[a, b], &[])?.is_empty() {
        return Ok(None);
    }
    let fork = solver.for_arm();
    let index = fork.next_integer_parameter.get();
    let Some(next) = index.checked_add(1) else {
        return Ok(None);
    };
    let n = ctx.fresh_symbol(
        index,
        SymbolOptions {
            domain: Some(build::call(ctx, "Integers", &[])?),
            ..Default::default()
        },
    )?;
    fork.next_integer_parameter.set(next);
    let pi = build::call(ctx, "pi", &[])?;
    let shift = build::multiply(ctx, &[build::integer(ctx, 2)?, pi, n])?;
    let straight = build::subtract(ctx, build::subtract(ctx, a, b)?, shift)?;
    let sum = build::add(ctx, &[a, b])?;
    let reflected = build::subtract(
        ctx,
        if sine {
            build::subtract(ctx, sum, pi)?
        } else {
            sum
        },
        shift,
    )?;
    let mut parts = Vec::new();
    for equation in [straight, reflected] {
        let cases = fork.solve(&[equation], &[x], depth + 1)?;
        let [case] = cases.as_slice() else {
            return Ok(None);
        };
        if !build::is_builtin(ctx, case.condition, F::True)?
            || !fork.definedness.borrow().is_empty()
        {
            // An implicit guard depending on n must not escape outside
            // this family's binding, or be lost when joining branches.
            return Ok(None);
        }
        let Some(roots) = value::finite_members(ctx, case.set)? else {
            return Ok(None);
        };
        for root in roots {
            parts.push(if build::mentions(ctx, root, &[n])? {
                value::image_set(ctx, root, &[n])?
            } else {
                value::finite_set(ctx, &[root])?
            });
        }
    }
    solver
        .next_integer_parameter
        .set(fork.next_integer_parameter.get());
    value::always(ctx, value::union(ctx, &parts)?).map(Some)
}

fn negative_term(ctx: &Ctx<'_>, term: Expr) -> Result<Option<Expr>, Error> {
    let minus_one = build::integer(ctx, -1)?;
    Ok(match build::builtin_arguments(ctx, term, F::Multiply)? {
        Some(&[a, b]) if a == minus_one => Some(b),
        Some(&[a, b]) if b == minus_one => Some(a),
        _ => None,
    })
}
