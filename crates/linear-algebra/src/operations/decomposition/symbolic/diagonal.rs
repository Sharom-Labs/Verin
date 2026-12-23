//! Exact spectral factors on symbolic triangular or diagonal input. A
//! rectangular diagonal SVD is just a stable order of coordinate axes and
//! the phase of each diagonal entry; no secular equation is needed.

use verin_kernel::{BuiltinFunction as F, Error, ErrorKind, Expr, FactBits, Value};

use super::{Branch, Dense, Result, Stop, set};
use crate::operations::{
    decomposition::{LEFT_POLAR, POLAR, SCHUR, SVD},
    spectral,
};
use crate::symbolic::divide;

fn unsupported(kind: &str) -> Stop {
    Error::new(
        ErrorKind::PrecisionNotReached,
        format!("no exact symbolic {kind} factors are available on this branch"),
    )
    .into()
}

fn zeros(branch: &Branch<'_, '_>, rows: usize, columns: usize) -> Dense {
    Dense {
        rows,
        columns,
        entries: vec![branch.zero; rows * columns],
    }
}

pub(super) fn schur(branch: &mut Branch<'_, '_>, a: &Dense, over: &Value) -> Result<Expr> {
    let n = a.rows;
    let reals = if spectral::real_domain(branch.ctx, over)? {
        branch
            .ctx
            .registry()
            .function("Reals")
            .map(|f| branch.ctx.construct(f, &[]))
            .transpose()?
    } else {
        None
    };
    let (mut upper, mut lower) = (true, true);
    for i in 0..n {
        branch.check()?;
        for j in 0..n {
            let value = a.entry(i, j);
            let facts = branch.ctx.facts(value)?;
            if !facts.is_finite_scalar() {
                return Err(unsupported("Schur"));
            }
            if i != j && !facts.bits.contains(FactBits::ZERO) {
                upper &= i < j;
                lower &= i > j;
            }
            if let Some(reals) = reals {
                branch.require(branch.ctx.construct_builtin(F::Element, &[value, reals])?)?;
            }
        }
    }
    if lower && !upper {
        // Reverse both axes by an orthogonal permutation, without needing
        // any comparisons between the eigenvalues on the diagonal.
        let mut q = zeros(branch, n, n);
        let mut t = zeros(branch, n, n);
        for i in 0..n {
            branch.check()?;
            set(&mut q, i, n - 1 - i, branch.one);
            for j in 0..n {
                set(&mut t, i, j, a.entry(n - 1 - i, n - 1 - j));
            }
        }
        return branch.publish(SCHUR, &[q, t]);
    }
    if !upper {
        for i in 0..n {
            branch.check()?;
            for j in 0..i {
                if branch.nonzero(a.entry(i, j))? {
                    // The nontriangular branch is not necessarily empty.
                    return Err(unsupported("Schur"));
                }
            }
        }
    }
    branch.publish(SCHUR, &[branch.identity(n), a.clone()])
}

struct Axis {
    index: usize,
    squared: Expr,
    length: Expr,
    phase: Option<Expr>,
}

fn axes(branch: &mut Branch<'_, '_>, a: &Dense, kind: &str) -> Result<Vec<Axis>> {
    let mut axes = Vec::with_capacity(a.rows.min(a.columns));
    for i in 0..a.rows {
        branch.check()?;
        for j in 0..a.columns {
            if i != j && branch.nonzero(a.entry(i, j))? {
                return Err(unsupported(kind));
            }
        }
        if i < a.columns {
            let z = a.entry(i, i);
            let (squared, length, phase) = if branch.nonzero(z)? {
                let weight = branch.norm(z)?;
                let length = spectral::singular::root(branch.ctx, weight)?;
                (weight, length, Some(divide(branch.ctx, z, length)?))
            } else {
                (branch.zero, branch.zero, None)
            };
            axes.push(Axis {
                index: i,
                squared,
                length,
                phase,
            });
        }
    }
    Ok(axes)
}

pub(super) fn svd(branch: &mut Branch<'_, '_>, a: &Dense, full: bool) -> Result<Expr> {
    let mut values = axes(branch, a, "singular value")?;
    for i in 1..values.len() {
        let mut j = i;
        while j > 0 && branch.greater(values[j].squared, values[j - 1].squared)? {
            values.swap(j, j - 1);
            j -= 1;
        }
    }
    let k = values.len();
    let (l, r) = if full { (a.rows, a.columns) } else { (k, k) };
    let mut u = zeros(branch, a.rows, l);
    let mut v = zeros(branch, a.columns, r);
    let mut s = zeros(branch, l, r);
    for (j, axis) in values.into_iter().enumerate() {
        set(&mut u, axis.index, j, axis.phase.unwrap_or(branch.one));
        set(&mut v, axis.index, j, branch.one);
        set(&mut s, j, j, axis.length);
    }
    for j in k..l {
        set(&mut u, j, j, branch.one);
    }
    for j in k..r {
        set(&mut v, j, j, branch.one);
    }
    branch.publish(SVD, &[u, s, v])
}

pub(super) fn polar(branch: &mut Branch<'_, '_>, a: &Dense, left: bool) -> Result<Expr> {
    let axes = axes(branch, a, "polar")?;
    let n = if left { a.rows } else { a.columns };
    let mut u = zeros(branch, a.rows, a.columns);
    let mut p = zeros(branch, n, n);
    for axis in axes {
        set(
            &mut u,
            axis.index,
            axis.index,
            axis.phase.unwrap_or(branch.zero),
        );
        set(&mut p, axis.index, axis.index, axis.length);
    }
    branch.publish(if left { LEFT_POLAR } else { POLAR }, &[u, p])
}
