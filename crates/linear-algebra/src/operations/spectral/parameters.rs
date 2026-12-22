//! Eigenspaces of triangular matrices and matrices with a quadratic
//! characteristic polynomial. Equality of eigenvalues and rank of
//! `A - λI` are tested independently: either can change on specialization.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, Value};

use super::{eigenspace, sequence, singular, source};
use crate::matrix::{Dense, read_dense, with_guards};
use crate::operations::{parameter_cases, reduction::Reduced};
use crate::symbolic::{
    integer, is_zero,
    reduction_cases::{conjunction, reduce_cases, under},
    subtract,
};

#[derive(Clone)]
struct Group {
    root: Expr,
    multiplicity: usize,
}

#[derive(Clone)]
struct Partition {
    groups: Vec<Group>,
    guards: Vec<Expr>,
}

pub(super) fn roots(ctx: &Ctx<'_>, dense: &Dense) -> Result<Vec<Expr>, Error> {
    let n = dense.rows;
    let mut upper = true;
    let mut lower = true;
    for i in 1..n {
        ctx.check()?;
        for j in 0..i {
            upper &= is_zero(ctx, dense.entry(i, j))?;
            lower &= is_zero(ctx, dense.entry(j, i))?;
        }
    }
    if upper || lower {
        return Ok((0..n).map(|i| dense.entry(i, i)).collect());
    }
    if n == 2 {
        let a = dense.entry(0, 0);
        let b = dense.entry(0, 1);
        let c = dense.entry(1, 0);
        let d = dense.entry(1, 1);
        let difference = subtract(ctx, a, d)?;
        let trace = ctx.add(a, d)?;
        let discr = ctx.add(
            ctx.multiply(difference, difference)?,
            ctx.multiply(integer(ctx, 4)?, ctx.multiply(b, c)?)?,
        )?;
        let root = singular::root(ctx, discr)?;
        let half = ctx.rational(verin_kernel::Rational::new(
            verin_kernel::Integer::ONE,
            verin_kernel::Integer::from_i64(2),
            ctx.run(),
        )?)?;
        return Ok(vec![
            ctx.multiply(half, ctx.add(trace, root)?)?,
            ctx.multiply(half, subtract(ctx, trace, root)?)?,
        ]);
    }
    Err(Error::new(
        ErrorKind::PrecisionNotReached,
        "no exact symbolic representation of this spectrum is available",
    ))
}

fn possible(ctx: &Ctx<'_>, guards: &[Expr], claim: Expr) -> Result<bool, Error> {
    let mut terms = guards.to_vec();
    terms.push(claim);
    Ok(under(ctx, integer(ctx, 0)?, conjunction(ctx, &terms)?)?.is_some())
}

fn matrices_at(
    ctx: &Ctx<'_>,
    work: &Dense,
    matrix: Expr,
    part: Partition,
    take: usize,
    out: &mut Vec<Expr>,
) -> Result<(), Error> {
    // All eigenspaces in a case must use the same parameter conditions.
    // Multiplicity is fixed by the root partition; geometric multiplicity
    // comes from the exact null space on each of its branches.
    let mut pending = vec![(0, Vec::new(), part.guards)];
    while let Some((at, seen, guards)) = pending.pop() {
        ctx.check()?;
        let Some(group) = part.groups.get(at) else {
            out.push(with_guards(ctx, sequence(ctx, &seen)?, &guards)?);
            if out.len() >= take {
                break;
            }
            continue;
        };
        let mut shifted = work.clone();
        for i in 0..work.rows {
            shifted.entries[i * work.columns + i] = subtract(ctx, shifted.entry(i, i), group.root)?;
        }
        for case in reduce_cases(ctx, &shifted, &guards, usize::MAX)?
            .into_iter()
            .rev()
        {
            if case.pivots.len() == work.columns {
                // λ is a proved characteristic root: A−λI has zero
                // determinant. The putative full-rank branch is empty.
                continue;
            }
            let reduced = Reduced::Symbolic(case);
            let space = eigenspace(
                ctx,
                matrix,
                group.root,
                group.multiplicity,
                &reduced.null_space(ctx)?,
            )?;
            let mut next = seen.clone();
            next.push(space);
            pending.push((at + 1, next, reduced.guards().to_vec()));
        }
    }
    Ok(())
}

pub(crate) fn cases(ctx: &Ctx<'_>, args: &[Value], take: usize) -> Result<Expr, Error> {
    let (matrix, guards) = source(ctx, "eigenvectors", args)?;
    let dense = read_dense(ctx, "eigenvectors", matrix)?;
    let roots = roots(ctx, &dense)?;
    let mut out = Vec::new();
    let mut pending = vec![(
        0,
        0,
        Partition {
            groups: Vec::new(),
            guards,
        },
    )];
    while let Some((at, candidate, mut part)) = pending.pop() {
        ctx.check()?;
        let Some(&root) = roots.get(at) else {
            matrices_at(ctx, &dense, matrix, part, take, &mut out)?;
            if out.len() >= take {
                break;
            }
            continue;
        };
        let Some(group) = part.groups.get(candidate) else {
            part.groups.push(Group {
                root,
                multiplicity: 1,
            });
            pending.push((at + 1, 0, part));
            continue;
        };
        if root == group.root {
            part.groups[candidate].multiplicity += 1;
            pending.push((at + 1, 0, part));
            continue;
        }
        let equal = ctx.construct_builtin(F::Equal, &[root, group.root])?;
        let different = ctx.construct_builtin(F::NotEqual, &[root, group.root])?;
        let sameness = match verin_core_functions::decide(ctx, equal)? {
            verin_kernel::Truth::True => Some(true),
            verin_kernel::Truth::False => Some(false),
            _ => None,
        };
        if sameness == Some(true) {
            part.groups[candidate].multiplicity += 1;
            pending.push((at + 1, 0, part));
        } else {
            if sameness.is_none() && possible(ctx, &part.guards, equal)? {
                let mut same = part.clone();
                same.guards.push(equal);
                same.groups[candidate].multiplicity += 1;
                pending.push((at + 1, 0, same));
            }
            if sameness == Some(false) || possible(ctx, &part.guards, different)? {
                if sameness.is_none() {
                    part.guards.push(different);
                }
                pending.push((at, candidate + 1, part));
            }
        }
    }
    parameter_cases::join_as(ctx, "eigenspace_cases", &out)
}
