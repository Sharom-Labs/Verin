//! A trigonometric equality with the same function on both sides needs
//! no principal inverse: solve each of the two periodic argument equations.

use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, Expr, NodeView, StandardDomain, SymbolOptions,
};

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
    let minus_one = build::integer(ctx, -1)?;
    if left == minus_one || right == minus_one {
        return tangent_product(solver, if left == minus_one { right } else { left }, x);
    }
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
    // Also when this method gives up: the index now belongs to an integer
    // symbol, and another method may want a real one.
    solver.next_integer_parameter.set(next);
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
        solver
            .next_integer_parameter
            .set(fork.next_integer_parameter.get());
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

/// Where both tangents exist, their product is 1 iff cos((a+b)x)=0.
/// At x=(2k+1)π/(2(a+b)), a pole of tan(ax) is the residue condition
/// a(2k+1) ≡ a+b (mod 2(a+b)); likewise for b. Both conditions repeat
/// after (a+b)/gcd(a,b) shifts of k, so every retained family is pole-free.
fn tangent_product(
    solver: &Solver<'_, '_>,
    product: Expr,
    x: Expr,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    let Some(&[left, right]) = build::builtin_arguments(ctx, product, F::Multiply)? else {
        return Ok(None);
    };
    let (Some(a), Some(b)) = (
        tangent_multiple(ctx, left, x)?,
        tangent_multiple(ctx, right, x)?,
    ) else {
        return Ok(None);
    };
    if matches!(domain::of(ctx, x)?, domain::Domain::Other(_)) {
        return Ok(None);
    }
    let sum = a + b;
    let (mut gcd, mut rem) = (a, b);
    while rem != 0 {
        (gcd, rem) = (rem, gcd % rem);
    }
    let period = sum / gcd;
    let residues: Vec<_> = (0..period)
        .filter(|&k| {
            let at = 2 * k + 1;
            [a, b].iter().all(|m| (m * at) % (2 * sum) != sum)
        })
        .collect();
    let (residues, period) = if residues.len() as i64 == period {
        (vec![0], 1)
    } else {
        (residues, period)
    };
    let index = solver.next_integer_parameter.get();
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
    let pi = build::call(ctx, "pi", &[])?;
    let step = build::divide(ctx, pi, build::integer(ctx, sum)?)?;
    let shift = build::multiply(ctx, &[step, build::integer(ctx, period)?, n])?;
    let mut sets = Vec::new();
    for residue in residues {
        let offset = build::divide(
            ctx,
            build::multiply(ctx, &[step, build::integer(ctx, 2 * residue + 1)?])?,
            build::integer(ctx, 2)?,
        )?;
        sets.push(value::image_set(
            ctx,
            build::add(ctx, &[offset, shift])?,
            &[n],
        )?);
    }
    solver.next_integer_parameter.set(next);
    value::always(ctx, value::union(ctx, &sets)?).map(Some)
}

fn tangent_multiple(ctx: &Ctx<'_>, term: Expr, x: Expr) -> Result<Option<i64>, Error> {
    let Some(&[argument]) = build::builtin_arguments(ctx, term, F::Tan)? else {
        return Ok(None);
    };
    if argument == x {
        return Ok(Some(1));
    }
    let Some(&[a, b]) = build::builtin_arguments(ctx, argument, F::Multiply)? else {
        return Ok(None);
    };
    let coefficient = if a == x {
        b
    } else if b == x {
        a
    } else {
        return Ok(None);
    };
    let NodeView::Integer(integer) = ctx.view(coefficient)? else {
        return Ok(None);
    };
    // Limit the number of emitted congruence classes, not the domain of x.
    Ok(integer.to_i64().filter(|m| (1..=16).contains(m)))
}
