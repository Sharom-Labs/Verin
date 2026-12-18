//! Elimination by substitution (part of `"auto"` for nonlinear systems):
//! an equation `α·u + r = 0` with `α` a nonzero rational and `r` free of
//! `u` gives `u = -r/α` for every parameter value. It is substituted into
//! the other equations, they are solved for the remaining unknowns, and
//! `u` is computed back from each solution.

use verin_kernel::{Ctx, Error, Expr, NodeView};

use crate::build;
use crate::operation::Solver;
use crate::polynomial::{self, Polynomial};
use crate::value::{self, Case};

pub(crate) fn solve(
    solver: &Solver<'_, '_>,
    forms: &[Expr],
    polynomials: &[Polynomial],
    unknowns: &[Expr],
    depth: u32,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    if unknowns.len() < 2 {
        return Ok(None);
    }
    let Some((equation, index, value)) = pivot(ctx, polynomials, unknowns)? else {
        return Ok(None);
    };
    let unknown = unknowns[index];
    let replacement = [(unknown, value)];
    let mut rest = Vec::with_capacity(forms.len() - 1);
    for (i, &form) in forms.iter().enumerate() {
        if i == equation {
            continue;
        }
        let Some(v) = build::substitute(ctx, form, &replacement)? else {
            return Ok(None);
        };
        rest.push(build::simplify_value(ctx, v)?);
    }
    let others: Vec<Expr> = unknowns.iter().copied().filter(|&u| u != unknown).collect();
    let inner = solver.solve(&rest, &others, depth)?;
    let mut cases = Vec::with_capacity(inner.len());
    for case in inner {
        let set = extend(solver, forms, unknowns, &others, index, value, case.set)?;
        cases.push(Case {
            condition: case.condition,
            set,
        });
    }
    Ok(Some(cases))
}

/// An equation linear in an unknown with a rational coefficient, that
/// unknown appearing in no other term: `(equation, unknown, value)`.
fn pivot(
    ctx: &Ctx<'_>,
    polynomials: &[Polynomial],
    unknowns: &[Expr],
) -> Result<Option<(usize, usize, Expr)>, Error> {
    for (equation, p) in polynomials.iter().enumerate() {
        'unknown: for index in 0..unknowns.len() {
            let mut alpha = None;
            let mut rest = Vec::new();
            for (exponents, coefficient) in &p.terms {
                match exponents[index] {
                    0 => rest.push((exponents.clone(), *coefficient)),
                    1 if exponents.iter().sum::<u32>() == 1 => alpha = Some(*coefficient),
                    _ => continue 'unknown,
                }
            }
            let Some(alpha) = alpha else { continue };
            if build::rational_value(ctx, alpha)?.is_none() {
                continue;
            }
            let rest = polynomial::expression(ctx, &Polynomial { terms: rest }, unknowns)?;
            let value = build::divide(ctx, build::negate(ctx, rest)?, alpha)?;
            return Ok(Some((equation, index, build::expand(ctx, value)?)));
        }
    }
    Ok(None)
}

/// The solutions of the full system from those of the rest: the
/// eliminated unknown's value computed back into each solution.
fn extend(
    solver: &Solver<'_, '_>,
    forms: &[Expr],
    unknowns: &[Expr],
    others: &[Expr],
    index: usize,
    value: Expr,
    set: Expr,
) -> Result<Expr, Error> {
    let ctx = solver.ctx;
    let mut parts = Vec::new();
    for part in value::union_parts(ctx, set)? {
        if let Some(members) = value::finite_members(ctx, part)? {
            let mut extended = Vec::with_capacity(members.len());
            for member in members {
                match full(ctx, others, index, value, member)? {
                    Some(element) => extended.push(element),
                    None => return solver.unsolved_set(forms, unknowns),
                }
            }
            parts.push(value::finite_set(ctx, &extended)?);
        } else if build::is_call(ctx, part, value::IMAGE_SET)? {
            let NodeView::Call { arguments, .. } = ctx.view(part)? else {
                return solver.unsolved_set(forms, unknowns);
            };
            let Some(element) = full(ctx, others, index, value, arguments[0])? else {
                return solver.unsolved_set(forms, unknowns);
            };
            parts.push(value::image_set(ctx, element, &arguments[1..])?);
        } else {
            parts.push(solver.unsolved_set(forms, unknowns)?);
        }
    }
    value::union(ctx, &parts)
}

fn full(
    ctx: &Ctx<'_>,
    others: &[Expr],
    index: usize,
    value: Expr,
    element: Expr,
) -> Result<Option<Expr>, Error> {
    let values = value::element_values(ctx, element, others.len())?;
    let replacements: Vec<(Expr, Expr)> = others
        .iter()
        .copied()
        .zip(values.iter().copied())
        .filter(|(u, v)| u != v)
        .collect();
    let Some(eliminated) = build::substitute(ctx, value, &replacements)? else {
        return Ok(None);
    };
    let eliminated = build::simplify_value(ctx, eliminated)?;
    let mut all = values;
    all.insert(index, eliminated);
    Ok(Some(value::element(ctx, &all)?))
}
