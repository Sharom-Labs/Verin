//! Independent blocks: equations that share no unknowns are solved apart
//! and their solutions combined (`x² + y² = 1 ∧ x + y = 2` and the same in
//! `u, v` solve as two systems of two unknowns, not one of four). Every
//! combination of the blocks' cases is a case; finite sets combine into
//! the tuples of their product. Linear systems are left whole (elimination
//! already treats them at once).

use cedar_kernel::{Error, Expr};

use crate::build;
use crate::operation::Solver;
use crate::polynomial;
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
        mentioned.push(indices);
    }
    let blocks = components(&mentioned, unknowns.len());
    if blocks.len() < 2 || blocks.iter().map(|(_, u)| u.len()).sum::<usize>() != unknowns.len() {
        return Ok(None);
    }
    let mut linear = true;
    for &form in forms {
        match polynomial::read(ctx, form, unknowns)? {
            Some(p) if p.total_degree() <= 1 => {}
            _ => {
                linear = false;
                break;
            }
        }
    }
    if linear {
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

/// The members of a finite set, or `None` for any other set.
fn finite(ctx: &cedar_kernel::Ctx<'_>, set: Expr) -> Result<Option<Vec<Expr>>, Error> {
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
