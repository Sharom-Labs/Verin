//! Elimination by substitution (part of `"auto"` for nonlinear systems):
//! an equation `α·u + r = 0` with `α` a nonzero rational and `r` free of
//! `u` gives `u = -r/α` for every parameter value. It is substituted into
//! the other equations, they are solved for the remaining unknowns, and
//! `u` is computed back from each solution.

use verin_kernel::{Ctx, Error, Expr};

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
    // The remaining unknowns follow their domains; the eliminated one was
    // computed without looking at its own.
    crate::domain::restrict(solver, cases, forms, unknowns).map(Some)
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
    let finite_coordinate = Some(unknowns[index]);
    let mut parts = Vec::new();
    for part in value::union_parts(ctx, set)? {
        if let Some(members) = value::finite_members(ctx, part)? {
            let mut extended = Vec::with_capacity(members.len());
            for member in members {
                match full(ctx, others, index, value, member, finite_coordinate)? {
                    Some(element) => extended.push(element),
                    None => return solver.unsolved_set(forms, unknowns),
                }
            }
            parts.push(value::finite_set(ctx, &extended)?);
        } else if let Some((arguments, restriction)) = value::image_parts(ctx, part)? {
            let Some(element) = full(ctx, others, index, value, arguments[0], None)? else {
                return solver.unsolved_set(forms, unknowns);
            };
            parts.push(value::image_set_where(
                ctx,
                element,
                &arguments[1..],
                restriction,
            )?);
        } else {
            parts.push(solver.unsolved_set(forms, unknowns)?);
        }
    }
    build::discharge_algebraic_guards(ctx, value::union(ctx, &parts)?)
}

fn full(
    ctx: &Ctx<'_>,
    others: &[Expr],
    index: usize,
    value: Expr,
    element: Expr,
    finite_coordinate: Option<Expr>,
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
    // A complex coordinate needs no membership test. Substitution already
    // gives its exact value, without building and isolating a new minimal
    // polynomial for a combination of independently represented roots.
    let eliminated = match build::expand(ctx, eliminated) {
        Ok(expanded) => expanded,
        Err(error) if matches!(error.kind, verin_kernel::ErrorKind::NotPolynomial) => {
            if let Some(unknown) = finite_coordinate
                && crate::domain::of(ctx, unknown)? == crate::domain::Domain::Complexes
            {
                eliminated
            } else {
                build::compose_value(ctx, eliminated)?
            }
        }
        Err(error) => return Err(error),
    };
    let mut all = values;
    all.insert(index, eliminated);
    Ok(Some(value::element(ctx, &all)?))
}
