//! Lower a vector equality to scalar coordinates, then publish its sets
//! against the original vector unknown. Local symbols can escape only as
//! bound parameters of an image set, never as conditions or unknowns.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, Integer, NodeView, SymbolOptions};

use crate::{
    build, function,
    operation::Solver,
    polynomial,
    value::{self, Case},
};

/// Finite-dimensional Cartesian powers, not points or unit-vector domains.
fn cartesian(ctx: &Ctx<'_>, symbol: Expr) -> Result<Option<(Expr, u32)>, Error> {
    let NodeView::Symbol(id) = ctx.view(symbol)? else {
        return Ok(None);
    };
    let Some(domain) = ctx.symbol_definition(id)?.domain else {
        return Ok(None);
    };
    let Some(&[entry, dimension]) = build::builtin_arguments(ctx, domain, F::Power)? else {
        return Ok(None);
    };
    if !(build::is_call(ctx, entry, "Reals")? || build::is_call(ctx, entry, "Complexes")?) {
        return Ok(None);
    }
    let NodeView::Integer(dimension) = ctx.view(dimension)? else {
        return Ok(None);
    };
    Ok(dimension
        .to_i64()
        .and_then(|n| u32::try_from(n).ok())
        .map(|n| (entry, n)))
}

fn components(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Vec<Expr>>, Error> {
    if build::is_call(ctx, e, "Vector")?
        && let NodeView::Call { arguments, .. } = ctx.view(e)?
    {
        return Ok(Some(arguments.to_vec()));
    }
    let Some((_, n)) = cartesian(ctx, e)? else {
        return Ok(None);
    };
    let mut coordinates = Vec::new();
    for i in 0..n {
        ctx.check()?;
        let index = ctx.integer(Integer::from_u64(u64::from(i)))?;
        coordinates.push(build::call(ctx, "vector_component", &[e, index])?);
    }
    Ok(Some(coordinates))
}

fn split(ctx: &Ctx<'_>, e: Expr, guards: &mut Vec<Expr>) -> Result<Expr, Error> {
    let e = ctx.force(e)?;
    if let NodeView::Guarded { value, conditions } = ctx.view(e)? {
        for &condition in conditions {
            if !guards.contains(&condition) {
                guards.push(condition);
            }
        }
        Ok(value)
    } else {
        Ok(e)
    }
}

pub(crate) fn solve(solver: &Solver<'_, '_>, equation: Expr, unknown: Expr) -> Result<Expr, Error> {
    let ctx = solver.ctx;
    let original = [equation];
    let unknowns = [unknown];
    let residual = || function::unsolved(ctx, &original, &unknowns);
    let unsolved = || value::solution(ctx, &original, &unknowns, &value::always(ctx, residual()?)?);
    if ctx.registry().function("Vector").is_none()
        || ctx.registry().function("vector_component").is_none()
    {
        return unsolved();
    }
    let Some((entry, _)) = cartesian(ctx, unknown)? else {
        return unsolved();
    };
    let Some(positions) = components(ctx, unknown)? else {
        return unsolved();
    };
    let mut guards = Vec::new();
    let condition = split(ctx, equation, &mut guards)?;
    let mut local = Vec::new();
    for i in 0..positions.len() {
        let index = u32::try_from(i).map_err(|_| crate::internal("too many vector coordinates"))?;
        local.push(ctx.fresh_symbol(
            u32::MAX - index,
            SymbolOptions {
                domain: Some(entry),
                ..Default::default()
            },
        )?);
    }
    let replacements: Vec<_> = positions.into_iter().zip(local.iter().copied()).collect();
    let mut forms = Vec::new();
    if let Some(&[left, right]) = build::builtin_arguments(ctx, condition, F::Equal)? {
        let left = split(ctx, left, &mut guards)?;
        let right = split(ctx, right, &mut guards)?;
        let (Some(left), Some(right)) = (components(ctx, left)?, components(ctx, right)?) else {
            return unsolved();
        };
        if left.len() != right.len() {
            return unsolved();
        }
        for (l, r) in left.into_iter().zip(right) {
            let form = build::subtract(ctx, l, r)?;
            let form = verin_rewriting::substitute_exact(ctx, form, &replacements)?;
            let form = split(ctx, form, &mut guards)?;
            if ctx.may_be_infinite(form)?
                || build::mentions(ctx, form, &unknowns)?
                || !polynomial::read(ctx, form, &local)?.is_some_and(|p| p.total_degree() <= 1)
            {
                return unsolved();
            }
            forms.push(form);
        }
    } else if build::is_builtin(ctx, condition, F::False)? {
        forms.push(build::integer(ctx, 1)?);
    } else if !build::is_builtin(ctx, condition, F::True)? {
        return unsolved();
    }
    if !parameter_only(ctx, &guards, &local, &unknowns)? {
        return unsolved();
    }
    let cases = solver.solve(&forms, &local, 0)?;
    guards.extend(solver.definedness.take());
    if !parameter_only(ctx, &guards, &local, &unknowns)? {
        return unsolved();
    }
    let mut lifted = Vec::new();
    for Case { condition, set } in cases {
        if !parameter_only(ctx, &[condition], &local, &unknowns)? {
            return unsolved();
        }
        let mut parts = Vec::new();
        for part in value::union_parts(ctx, set)? {
            let mapped = lift(ctx, part, &local, &unknowns)?;
            parts.push(match mapped {
                Some(set) => set,
                None => residual()?,
            });
        }
        lifted.push(Case {
            condition,
            set: value::union(ctx, &parts)?,
        });
    }
    let result = value::solution(ctx, &original, &unknowns, &lifted)?;
    ctx.guarded(result, &guards)
}

fn parameter_only(
    ctx: &Ctx<'_>,
    terms: &[Expr],
    local: &[Expr],
    original: &[Expr],
) -> Result<bool, Error> {
    for &term in terms {
        if build::mentions(ctx, term, local)? || build::mentions(ctx, term, original)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn lift(
    ctx: &Ctx<'_>,
    set: Expr,
    local: &[Expr],
    original: &[Expr],
) -> Result<Option<Expr>, Error> {
    let vector = |element, bound: &[Expr]| -> Result<Option<Expr>, Error> {
        let mut guards = Vec::new();
        let element = split(ctx, element, &mut guards)?;
        let coordinates = value::element_values(ctx, element, local.len())?;
        let vector = build::call(ctx, "Vector", &coordinates)?;
        let vector = ctx.guarded(vector, &guards)?;
        let unbound: Vec<_> = local
            .iter()
            .copied()
            .filter(|x| !bound.contains(x))
            .collect();
        Ok(parameter_only(ctx, &[vector], &unbound, original)?.then_some(vector))
    };
    if let Some(members) = value::finite_members(ctx, set)? {
        let mut vectors = Vec::new();
        for member in members {
            let Some(member) = vector(member, &[])? else {
                return Ok(None);
            };
            vectors.push(member);
        }
        return value::finite_set(ctx, &vectors).map(Some);
    }
    if let Some(([element, bound @ ..], restriction)) = value::image_parts(ctx, set)? {
        let unbound: Vec<_> = local
            .iter()
            .copied()
            .filter(|x| !bound.contains(x))
            .collect();
        if let Some(r) = restriction
            && !parameter_only(ctx, &[r], &unbound, original)?
        {
            return Ok(None);
        }
        if let Some(element) = vector(*element, bound)? {
            return value::image_set_where(ctx, element, bound, restriction).map(Some);
        }
    }
    Ok(None)
}
