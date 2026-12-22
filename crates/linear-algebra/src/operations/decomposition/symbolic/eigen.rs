//! Exact change of basis from guarded eigenspaces. A two-by-two repeated
//! eigenvalue needs at most one chain of length two.

use verin_kernel::{BuiltinFunction as F, Error, ErrorKind, Expr, Value};

use super::{Branch, Dense, Result, Stop, set};
use crate::matrix::split_guards;
use crate::operations::{parameter_cases, spectral};
use crate::symbolic::subtract;

pub(super) fn cases(
    ctx: &verin_kernel::Ctx<'_>,
    args: &[Value],
    matrix: &Dense,
    head: &str,
    jordan: bool,
    take: usize,
) -> std::result::Result<Expr, Error> {
    let real_only = spectral::real_domain(ctx, &args[2])?;
    let sequence = spectral::parameters::cases(ctx, &args[..1], usize::MAX)?;
    let mut answers = Vec::new();
    'cases: for case in parameter_cases::cases(ctx, sequence)? {
        let (body, guards) = split_guards(ctx, case)?;
        let mut branches = vec![guards];
        while let Some(guards) = branches.pop() {
            ctx.check()?;
            let mut branch = Branch::new(ctx, guards)?;
            match assemble(&mut branch, matrix, body, jordan, real_only) {
                Ok(value) => {
                    answers.push(value);
                    if answers.len() >= take {
                        break 'cases;
                    }
                }
                Err(Stop::Split(yes, no)) => {
                    let mut other = branch.guards.clone();
                    other.push(no);
                    branches.push(other);
                    branch.guards.push(yes);
                    branches.push(branch.guards);
                }
                Err(Stop::Empty) => {}
                Err(Stop::Error(err)) => return Err(err),
            }
        }
    }
    if !jordan && answers.is_empty() {
        return Err(Error::new(
            ErrorKind::NotDiagonalizable,
            "no eigenbasis exists under the selected conditions",
        ));
    }
    parameter_cases::join_as(ctx, head, &answers)
}

fn assemble(
    branch: &mut Branch<'_, '_>,
    a: &Dense,
    sequence: Expr,
    jordan: bool,
    real_only: bool,
) -> Result<Expr> {
    let ctx = branch.ctx;
    let (fields, _) = spectral::fields(ctx, sequence, "math_sequence")?;
    let mut basis = Vec::with_capacity(a.rows);
    let mut diagonal = Vec::with_capacity(a.rows);
    for &space in spectral::tuple(ctx, fields[0])? {
        let (fields, _) = spectral::fields(ctx, space, "eigenspace")?;
        let lambda = fields[0];
        if real_only {
            let Some(reals) = ctx.registry().function("Reals") else {
                return Err(super::super::internal("missing real domain").into());
            };
            let domain = ctx.construct(reals, &[])?;
            branch.require(ctx.construct_builtin(F::Element, &[lambda, domain])?)?;
        }
        for &column in spectral::tuple(ctx, fields[2])? {
            basis.push(column);
            diagonal.push(lambda);
        }
    }
    let n = a.rows;
    let head = if jordan {
        "jordan_decomposition"
    } else {
        "eigen_decomposition"
    };
    let mut p = Dense {
        rows: n,
        columns: n,
        entries: vec![branch.zero; n * n],
    };
    let mut d = p.clone();
    if basis.len() == n {
        for (j, (&column, &lambda)) in basis.iter().zip(&diagonal).enumerate() {
            let Some(components) = crate::geometry::explicit_vector(ctx, column)? else {
                return Err(super::super::internal("expected an explicit eigenvector").into());
            };
            for (i, &component) in components.iter().enumerate() {
                set(&mut p, i, j, component);
            }
            set(&mut d, j, j, lambda);
        }
        return branch.publish(head, &[p, d]);
    }
    if !jordan {
        return Err(Stop::Empty);
    }
    let (2, [lambda]) = (n, diagonal.as_slice()) else {
        return Err(Error::new(
            ErrorKind::PrecisionNotReached,
            "no exact symbolic Jordan chain construction is available for this shape",
        )
        .into());
    };
    // With one eigenvalue and one eigenvector, N = A−λI is nonzero and
    // satisfies N²=0. Any nonzero column N e_j starts a chain (N e_j, e_j).
    for j in 0..n {
        let mut column: Vec<_> = (0..n).map(|i| a.entry(i, j)).collect();
        column[j] = subtract(ctx, column[j], *lambda)?;
        if super::orthogonal::nonzero(branch, &column)? {
            for (i, v) in column.into_iter().enumerate() {
                set(&mut p, i, 0, v);
            }
            set(&mut p, j, 1, branch.one);
            set(&mut d, 0, 0, *lambda);
            set(&mut d, 0, 1, branch.one);
            set(&mut d, 1, 1, *lambda);
            return branch.publish(head, &[p, d]);
        }
    }
    Err(Stop::Empty)
}
