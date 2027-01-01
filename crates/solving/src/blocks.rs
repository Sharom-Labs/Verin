//! Independent blocks: equations that share no unknowns are solved apart
//! and their solutions combined (`x² + y² = 1 ∧ x + y = 2` and the same in
//! `u, v` solve as two systems of two unknowns, not one of four). Every
//! combination of the blocks' cases is a case; finite sets combine into
//! the tuples of their product. Called only for systems that are not
//! linear (elimination treats a linear system at once).

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, Truth};

use crate::build;
use crate::operation::Solver;
use crate::value::{self, Case};

/// A block's unknowns (indices) and the members of its finite set.
type Members = (Vec<usize>, Vec<Expr>);

/// The most solutions a product may list.
const LARGEST_PRODUCT: usize = 4_096;

pub(crate) fn solve(
    solver: &Solver<'_, '_>,
    forms: &[Expr],
    unknowns: &[Expr],
    depth: u32,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    if forms.len() < 2 || unknowns.len() < 2 {
        return Ok(None);
    }
    // The unknowns of each equation, as indices.
    let mut mentioned = Vec::with_capacity(forms.len());
    for &form in forms {
        let symbols = build::symbols(ctx, form)?;
        let indices: Vec<usize> = (0..unknowns.len())
            .filter(|&i| symbols.contains(&unknowns[i]))
            .collect();
        // An equation without unknowns is a condition on every block.
        if indices.is_empty() {
            return Ok(None);
        }
        mentioned.push(indices);
    }
    let blocks = components(&mentioned, unknowns.len());
    if blocks.len() < 2 || blocks.iter().map(|(_, u)| u.len()).sum::<usize>() != unknowns.len() {
        return Ok(None);
    }
    // Each combination: its condition and, per block, its members.
    let mut combined: Vec<(Expr, Vec<Members>)> = vec![(build::truth(ctx, true)?, Vec::new())];
    for (equations, indices) in &blocks {
        let block_forms: Vec<Expr> = equations.iter().map(|&i| forms[i]).collect();
        let block_unknowns: Vec<Expr> = indices.iter().map(|&i| unknowns[i]).collect();
        let cases = solver.solve(&block_forms, &block_unknowns, depth)?;
        let mut next = Vec::new();
        for (condition, parts) in &combined {
            for case in &cases {
                let Some(members) = finite(ctx, case.set)? else {
                    return Ok(None);
                };
                let Some(both) = build::conjunction(ctx, &[*condition, case.condition])? else {
                    continue;
                };
                let mut parts = parts.clone();
                parts.push((indices.clone(), members));
                next.push((both, parts));
            }
        }
        combined = next;
    }
    let mut cases = Vec::with_capacity(combined.len());
    for (condition, parts) in combined {
        let count: usize = parts.iter().map(|(_, m)| m.len()).product();
        if count > LARGEST_PRODUCT {
            return Ok(None);
        }
        let mut elements: Vec<Vec<Expr>> = vec![unknowns.to_vec()];
        for (indices, members) in &parts {
            let mut grown = Vec::with_capacity(elements.len() * members.len());
            for values in &elements {
                for &member in members {
                    let mut values = values.clone();
                    let parts = value::element_values(ctx, member, indices.len())?;
                    for (&index, part) in indices.iter().zip(parts) {
                        values[index] = part;
                    }
                    grown.push(values);
                }
            }
            elements = grown;
        }
        let mut members = Vec::with_capacity(elements.len());
        for values in &elements {
            members.push(value::element(ctx, values)?);
        }
        cases.push(Case {
            condition,
            set: value::finite_set(ctx, &members)?,
        });
    }
    Ok(Some(cases))
}

/// A square system of explicit assignments, solved in dependency order.
/// Eliminate only a unit-coefficient variable whose assigned value is
/// independent of all remaining unknowns. Each step is then equivalent to
/// substituting the one possible value and dropping that assignment.
/// Partial right sides are left to the general solver.
pub(crate) fn assignments(
    ctx: &Ctx<'_>,
    forms: &[Expr],
    unknowns: &[Expr],
) -> Result<Option<Vec<Case>>, Error> {
    if !(2..=16).contains(&unknowns.len()) || forms.len() != unknowns.len() {
        return Ok(None);
    }
    for &unknown in unknowns {
        if !ctx.facts(unknown)?.is_finite_scalar() {
            return Ok(None);
        }
    }
    let mut pending = forms.to_vec();
    let mut unassigned = unknowns.to_vec();
    let mut assigned = Vec::with_capacity(unknowns.len());
    while !unassigned.is_empty() {
        ctx.check()?;
        let mut next = None;
        for (i, &form) in pending.iter().enumerate() {
            let Some(terms) = build::builtin_arguments(ctx, form, F::Add)? else {
                continue;
            };
            for (j, &unknown) in unassigned.iter().enumerate() {
                let negative = build::negate(ctx, unknown)?;
                let Some(k) = terms
                    .iter()
                    .position(|&term| term == unknown || term == negative)
                else {
                    continue;
                };
                let others: Vec<_> = terms
                    .iter()
                    .enumerate()
                    .filter_map(|(l, &term)| (l != k).then_some(term))
                    .collect();
                let mut independent = true;
                for &term in &others {
                    if build::mentions(ctx, term, &unassigned)? {
                        independent = false;
                        break;
                    }
                }
                if independent {
                    let sum = build::add(ctx, &others)?;
                    let right = if terms[k] == unknown {
                        build::negate(ctx, sum)?
                    } else {
                        sum
                    };
                    if ctx.facts(right)?.is_finite_scalar()
                        && verin_core_functions::generator_guards(ctx, &[right], &[])?.is_empty()
                    {
                        next = Some((i, j, right));
                        break;
                    }
                }
            }
            if next.is_some() {
                break;
            }
        }
        let Some((i, j, right)) = next else {
            return Ok(None);
        };
        pending.swap_remove(i);
        let unknown = unassigned.swap_remove(j);
        match crate::domain::admits(ctx, right, unknown)? {
            Truth::True => {}
            Truth::False => return Ok(Some(value::always(ctx, value::empty_set(ctx)?)?)),
            _ => return Ok(None),
        }
        for form in &mut pending {
            let Some(replaced) = build::substitute(ctx, *form, &[(unknown, right)])? else {
                return Ok(None);
            };
            *form = replaced;
        }
        assigned.push((unknown, right));
    }
    let values = unknowns
        .iter()
        .map(|unknown| {
            assigned
                .iter()
                .find(|(u, _)| u == unknown)
                .map(|(_, value)| *value)
                .ok_or_else(|| crate::internal("assignment missing its unknown"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let element = value::element(ctx, &values)?;
    Ok(Some(value::always(
        ctx,
        value::finite_set(ctx, &[element])?,
    )?))
}

/// The members of a finite set, or `None` for any other set.
fn finite(ctx: &verin_kernel::Ctx<'_>, set: Expr) -> Result<Option<Vec<Expr>>, Error> {
    match value::union_parts(ctx, set)?.as_slice() {
        [part] => value::finite_members(ctx, *part),
        _ => Ok(None),
    }
}

/// The connected blocks of equations linked by shared unknowns: each the
/// equations' indices and the unknowns' indices, in order.
fn components(mentioned: &[Vec<usize>], count: usize) -> Vec<(Vec<usize>, Vec<usize>)> {
    let mut parent: Vec<usize> = (0..count).collect();
    fn root(parent: &mut [usize], mut i: usize) -> usize {
        while parent[i] != i {
            parent[i] = parent[parent[i]];
            i = parent[i];
        }
        i
    }
    for indices in mentioned {
        for pair in indices.windows(2) {
            let (a, b) = (root(&mut parent, pair[0]), root(&mut parent, pair[1]));
            parent[a] = b;
        }
    }
    let mut blocks: Vec<(usize, Vec<usize>, Vec<usize>)> = Vec::new();
    for (equation, indices) in mentioned.iter().enumerate() {
        let Some(&first) = indices.first() else {
            continue;
        };
        let r = root(&mut parent, first);
        match blocks.iter_mut().find(|(b, _, _)| *b == r) {
            Some((_, equations, _)) => equations.push(equation),
            None => blocks.push((r, vec![equation], Vec::new())),
        }
    }
    for unknown in 0..count {
        let r = root(&mut parent, unknown);
        if let Some((_, _, unknowns)) = blocks.iter_mut().find(|(b, _, _)| *b == r) {
            unknowns.push(unknown);
        }
    }
    blocks.into_iter().map(|(_, e, u)| (e, u)).collect()
}
