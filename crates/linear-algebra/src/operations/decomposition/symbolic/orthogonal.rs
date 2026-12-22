//! Orthogonal basis construction without radicals in elimination. Each
//! residual is either zero on the current branch or has a positive length.

use verin_kernel::Expr;

use super::{Branch, Dense, Result, Stop, set, swap_columns};
use crate::operations::decomposition::{HESSENBERG, QR, QRP};
use crate::operations::spectral::singular::root;
use crate::symbolic::divide;

struct Basis {
    columns: Vec<Vec<Expr>>,
    norms: Vec<Expr>,
    rows: usize,
}

impl Basis {
    fn new(rows: usize) -> Self {
        Self {
            columns: Vec::new(),
            norms: Vec::new(),
            rows,
        }
    }

    fn remove(branch: &mut Branch<'_, '_>, v: &mut [Expr], u: &[Expr], norm: Expr) -> Result<Expr> {
        let dot = dot(branch, u, v)?;
        let projection = branch.ratio(dot, norm)?;
        for (v, &u) in v.iter_mut().zip(u) {
            *v = branch.subtract_product(*v, projection, u)?;
        }
        Ok(projection)
    }

    fn replace_zero(&self, branch: &mut Branch<'_, '_>) -> Result<(Vec<Expr>, Expr)> {
        for i in 0..self.rows {
            branch.check()?;
            let mut candidate = vec![branch.zero; self.rows];
            candidate[i] = branch.one;
            for (u, &norm) in self.columns.iter().zip(&self.norms) {
                Self::remove(branch, &mut candidate, u, norm)?;
            }
            if nonzero(branch, &candidate)? {
                let length = dot(branch, &candidate, &candidate)?;
                return Ok((candidate, length));
            }
        }
        // On a consistent branch, coordinate vectors always extend a
        // proper orthogonal subspace. No result is possible on this path.
        Err(Stop::Empty)
    }

    fn push(&mut self, v: Vec<Expr>, norm: Expr) {
        self.columns.push(v);
        self.norms.push(norm);
    }

    fn normalized(&self, branch: &Branch<'_, '_>) -> Result<(Dense, Vec<Expr>)> {
        let n = self.columns.len();
        let scales = self
            .norms
            .iter()
            .map(|&d| root(branch.ctx, d))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let mut q = filled(self.rows, n, branch.zero);
        for (j, u) in self.columns.iter().enumerate() {
            branch.check()?;
            let length = scales[j];
            for (i, &entry) in u.iter().enumerate() {
                set(&mut q, i, j, divide(branch.ctx, entry, length)?);
            }
        }
        Ok((q, scales))
    }
}

fn filled(rows: usize, columns: usize, e: Expr) -> Dense {
    Dense {
        rows,
        columns,
        entries: vec![e; rows * columns],
    }
}

fn dot(branch: &mut Branch<'_, '_>, a: &[Expr], b: &[Expr]) -> Result<Expr> {
    let mut sum = branch.zero;
    for (&a, &b) in a.iter().zip(b) {
        let product = branch.ctx.multiply(branch.conjugate(a)?, b)?;
        sum = branch.ctx.add(sum, product)?;
    }
    branch.normalized(sum)
}

/// Prefer an entry already proved nonzero to splitting on an earlier one.
pub(super) fn nonzero(branch: &Branch<'_, '_>, v: &[Expr]) -> Result<bool> {
    let mut undecided = None;
    for &entry in v {
        match branch.nonzero(entry) {
            Ok(true) => return Ok(true),
            Ok(false) => {}
            Err(split @ Stop::Split(..)) => {
                undecided.get_or_insert(split);
            }
            Err(other) => return Err(other),
        }
    }
    undecided.map_or(Ok(false), Err)
}

pub(super) fn qr(branch: &mut Branch<'_, '_>, a: &Dense, full: bool, pivot: bool) -> Result<Expr> {
    let (m, n) = (a.rows, a.columns);
    let count = if full { m } else { m.min(n) };
    let mut residual: Vec<Vec<_>> = (0..n)
        .map(|j| (0..m).map(|i| a.entry(i, j)).collect())
        .collect();
    let mut r = filled(count, n, branch.zero);
    let mut order: Vec<_> = (0..n).collect();
    let mut basis = Basis::new(m);
    for k in 0..count {
        branch.check()?;
        if pivot && k < n {
            let mut best = k;
            let mut largest = dot(branch, &residual[k], &residual[k])?;
            for (j, v) in residual.iter().enumerate().skip(k + 1) {
                let candidate = dot(branch, v, v)?;
                if branch.greater(candidate, largest)? {
                    largest = candidate;
                    best = j;
                }
            }
            residual.swap(k, best);
            order.swap(k, best);
            swap_columns(&mut r, k, best);
        }
        let (u, norm) = if k < n && nonzero(branch, &residual[k])? {
            let u = std::mem::take(&mut residual[k]);
            let norm = dot(branch, &u, &u)?;
            set(&mut r, k, k, branch.one);
            (u, norm)
        } else {
            basis.replace_zero(branch)?
        };
        for (j, v) in residual.iter_mut().enumerate().skip(k + 1) {
            let projection = Basis::remove(branch, v, &u, norm)?;
            set(&mut r, k, j, projection);
        }
        basis.push(u, norm);
    }
    let (q, scales) = basis.normalized(branch)?;
    for (i, &length) in scales.iter().enumerate() {
        for j in i..n {
            let entry = branch.ctx.multiply(length, r.entry(i, j))?;
            set(&mut r, i, j, entry);
        }
    }
    if pivot {
        branch.publish(QRP, &[q, r, branch.permutation(&order, false)])
    } else {
        branch.publish(QR, &[q, r])
    }
}

pub(super) fn hessenberg(branch: &mut Branch<'_, '_>, a: &Dense) -> Result<Expr> {
    let n = a.rows;
    let mut basis = Basis::new(n);
    let mut h = filled(n, n, branch.zero);
    let mut residual = vec![branch.zero; n];
    for j in 0..n {
        branch.check()?;
        let (u, norm) = if nonzero(branch, &residual)? {
            let norm = dot(branch, &residual, &residual)?;
            set(&mut h, j, j - 1, branch.one);
            (residual, norm)
        } else {
            basis.replace_zero(branch)?
        };
        let mut next = vec![branch.zero; n];
        for (i, total) in next.iter_mut().enumerate() {
            for (k, &entry) in u.iter().enumerate() {
                let term = branch.ctx.multiply(a.entry(i, k), entry)?;
                *total = branch.ctx.add(*total, term)?;
            }
            *total = branch.normalized(*total)?;
        }
        basis.push(u, norm);
        for (i, (u, &norm)) in basis.columns.iter().zip(&basis.norms).enumerate() {
            let projection = Basis::remove(branch, &mut next, u, norm)?;
            set(&mut h, i, j, projection);
        }
        residual = next;
    }
    let (q, scales) = basis.normalized(branch)?;
    for (i, &numerator) in scales.iter().enumerate() {
        for (j, &denominator) in scales.iter().enumerate().skip(i.saturating_sub(1)) {
            let term = branch.ctx.multiply(numerator, h.entry(i, j))?;
            set(&mut h, i, j, divide(branch.ctx, term, denominator)?);
        }
    }
    branch.publish(HESSENBERG, &[q, h])
}
