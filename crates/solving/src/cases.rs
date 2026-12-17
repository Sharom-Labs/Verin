//! Complete case splits over the parameters, as `integrate` makes them.
//!
//! A generic answer holds where its guards do: conditions `p ≠ 0` on the
//! parameters (pivots, leading coefficients). Each `p` is factored. For
//! each irreducible factor `f`, in order, the case `f = 0` (with the
//! earlier factors nonzero) is solved again: where `f` is linear in a
//! parameter symbol with a rational coefficient, that parameter is
//! substituted and the equations solved anew; otherwise, or past the
//! deepest level, the case is unsolved. The generic
//! answer, where every factor is nonzero, comes first. The cases never overlap and
//! cover every parameter value.

use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView, Value};

use crate::build::{self, builtin_arguments};
use crate::operation::{DEEPEST_CASE, Solver};
use crate::polynomial;
use crate::value::{self, Case};

pub(crate) fn split(
    solver: &Solver<'_, '_>,
    forms: &[Expr],
    unknowns: &[Expr],
    generic: Expr,
    guards: &[Expr],
    depth: u32,
) -> Result<Vec<Case>, Error> {
    let ctx = solver.ctx;
    if guards.is_empty() {
        return value::always(ctx, generic);
    }
    let mut factors: Vec<Expr> = Vec::new();
    let mut opaque: Vec<Expr> = Vec::new();
    for &guard in guards {
        match builtin_arguments(ctx, guard, BuiltinFunction::NotEqual)? {
            Some(&[left, right]) => {
                let p = build::subtract(ctx, left, right)?;
                for factor in irreducible_factors(ctx, p)? {
                    if !factors.contains(&factor) {
                        factors.push(factor);
                    }
                }
            }
            _ => opaque.push(guard),
        }
    }
    let zero = build::integer(ctx, 0)?;
    let mut cases = generic_cases(solver, forms, unknowns, generic, &factors, &opaque)?;
    for (index, &factor) in factors.iter().enumerate() {
        let solved = if depth < DEEPEST_CASE {
            solve_linear(ctx, factor)?
        } else {
            None
        };
        let Some((parameter, value)) = solved else {
            let mut parts = vec![build::equal(ctx, factor, zero)?];
            for &earlier in &factors[..index] {
                parts.push(build::not_equal(ctx, earlier, zero)?);
            }
            if let Some(condition) = build::conjunction(ctx, &parts)? {
                cases.push(Case {
                    condition,
                    set: solver.unsolved_set(forms, unknowns)?,
                });
            }
            continue;
        };
        let replacement = [(parameter, value)];
        let mut parts = vec![build::equal(ctx, parameter, value)?];
        let mut possible = true;
        for &earlier in &factors[..index] {
            match build::substitute(ctx, earlier, &replacement)? {
                Some(earlier) => parts.push(build::not_equal(ctx, earlier, zero)?),
                None => possible = false,
            }
        }
        let Some(condition) = build::conjunction(ctx, &parts)? else {
            continue;
        };
        if !possible {
            continue;
        }
        let mut special = Vec::with_capacity(forms.len());
        let mut defined = true;
        for &form in forms {
            match build::substitute(ctx, form, &replacement)? {
                Some(form) => special.push(form),
                None => defined = false,
            }
        }
        if !defined {
            // The equations mean nothing at this parameter value, so no
            // value of the unknowns satisfies them.
            cases.push(Case {
                condition,
                set: value::empty_set(ctx)?,
            });
            continue;
        }
        for case in solver.solve(&special, unknowns, depth + 1)? {
            if let Some(condition) = build::conjunction(ctx, &[condition, case.condition])? {
                cases.push(Case {
                    condition,
                    set: case.set,
                });
            }
        }
    }
    Ok(cases)
}

/// The generic answer where every factor is nonzero (and the opaque
/// guards hold), and the unsolved case where an opaque guard fails.
fn generic_cases(
    solver: &Solver<'_, '_>,
    forms: &[Expr],
    unknowns: &[Expr],
    generic: Expr,
    factors: &[Expr],
    opaque: &[Expr],
) -> Result<Vec<Case>, Error> {
    let ctx = solver.ctx;
    let zero = build::integer(ctx, 0)?;
    let mut parts = Vec::with_capacity(factors.len());
    for &factor in factors {
        parts.push(build::not_equal(ctx, factor, zero)?);
    }
    let mut cases = Vec::new();
    let Some(generic_condition) = build::conjunction(ctx, &parts)? else {
        return Ok(cases);
    };
    let mut with_opaque = vec![generic_condition];
    with_opaque.extend_from_slice(opaque);
    if let Some(condition) = build::conjunction(ctx, &with_opaque)? {
        cases.push(Case {
            condition,
            set: generic,
        });
    }
    if opaque.is_empty() {
        return Ok(cases);
    }
    let all = build::conjunction(ctx, opaque)?.unwrap_or(build::truth(ctx, false)?);
    let negated = ctx.construct_builtin(BuiltinFunction::Not, &[all])?;
    if let Some(condition) = build::conjunction(ctx, &[generic_condition, negated])? {
        cases.push(Case {
            condition,
            set: solver.unsolved_set(forms, unknowns)?,
        });
    }
    Ok(cases)
}

/// The distinct factors of `p` that mention a symbol, numbers and
/// multiplicities dropped.
fn irreducible_factors(ctx: &Ctx<'_>, p: Expr) -> Result<Vec<Expr>, Error> {
    let factored = build::operation(ctx, "factor", &[Value::Expr(p)])?;
    let factored = match ctx.view(factored)? {
        NodeView::Guarded { value, .. } => value,
        _ => factored,
    };
    let parts = match builtin_arguments(ctx, factored, BuiltinFunction::Multiply)? {
        Some(parts) => parts.to_vec(),
        None => vec![factored],
    };
    let mut result = Vec::new();
    for part in parts {
        let base = match builtin_arguments(ctx, part, BuiltinFunction::Power)? {
            Some(&[base, exponent]) if matches!(ctx.view(exponent)?, NodeView::Integer(_)) => base,
            _ => part,
        };
        if !cedar_rewriting::free_symbols(ctx, base)?.is_empty() && !result.contains(&base) {
            result.push(base);
        }
    }
    Ok(result)
}

/// `f = 0` solved for a parameter symbol in which `f` is linear with a
/// rational coefficient: `(parameter, value)`.
fn solve_linear(ctx: &Ctx<'_>, f: Expr) -> Result<Option<(Expr, Expr)>, Error> {
    for symbol in cedar_rewriting::free_symbols(ctx, f)? {
        let Some(p) = polynomial::read(ctx, f, &[symbol])? else {
            continue;
        };
        if p.total_degree() != 1 {
            continue;
        }
        let slope = p.coefficient(ctx, &[1])?;
        if build::rational_value(ctx, slope)?.is_none() {
            continue;
        }
        let constant = p.coefficient(ctx, &[0])?;
        let value = build::divide(ctx, build::negate(ctx, constant)?, slope)?;
        let value = build::expand(ctx, value)?;
        return Ok(Some((symbol, value)));
    }
    Ok(None)
}
