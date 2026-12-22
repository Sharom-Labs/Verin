//! Gram–Schmidt over the rationals, postponing every square root.

use verin_execution::Run;
use verin_kernel::{Error, ErrorKind, Rational};

use super::rational::RationalMatrix as Matrix;
use super::triangular::{permutation, swap_columns};

pub(crate) struct Qr {
    /// Unnormalized orthogonal columns B and their squared lengths s.
    pub basis: Matrix,
    pub norms_squared: Vec<Rational>,
    /// A·P = B·coefficients, so R = diag(sqrt(s))·coefficients.
    pub coefficients: Matrix,
    pub p: Option<Matrix>,
}

fn norm_squared(v: &[Rational], run: &Run) -> Result<Rational, Error> {
    let mut sum = Rational::ZERO;
    for value in v {
        sum = sum.add(&value.multiply(value, run)?, run)?;
    }
    Ok(sum)
}

fn projection(
    v: &[Rational],
    u: &[Rational],
    norm: &Rational,
    run: &Run,
) -> Result<Rational, Error> {
    let mut dot = Rational::ZERO;
    for (x, y) in v.iter().zip(u) {
        dot = dot.add(&x.multiply(y, run)?, run)?;
    }
    Ok(dot.divide(norm, run)?)
}

fn remove(
    v: &mut [Rational],
    u: &[Rational],
    coefficient: &Rational,
    run: &Run,
) -> Result<(), Error> {
    if !coefficient.is_zero() {
        for (value, basis) in v.iter_mut().zip(u) {
            *value = value.subtract(&coefficient.multiply(basis, run)?, run)?;
        }
    }
    Ok(())
}

/// Complete a basis deterministically, even if the next data column is
/// dependent. Standard basis vectors span the space, so one succeeds.
fn complement(
    dimension: usize,
    basis: &[Vec<Rational>],
    squared: &[Rational],
    run: &Run,
) -> Result<(Vec<Rational>, Rational), Error> {
    for i in 0..dimension {
        run.check()?;
        let mut v = vec![Rational::ZERO; dimension];
        v[i] = Rational::ONE;
        for (u, norm) in basis.iter().zip(squared) {
            let factor = projection(&v, u, norm, run)?;
            remove(&mut v, u, &factor, run)?;
        }
        let norm = norm_squared(&v, run)?;
        if !norm.is_zero() {
            return Ok((v, norm));
        }
    }
    Err(Error::new(
        ErrorKind::Internal,
        "could not complete an orthogonal basis",
    ))
}

pub(crate) fn qr(a: &Matrix, full: bool, pivot: bool, run: &Run) -> Result<Qr, Error> {
    let (m, n) = (a.rows, a.columns);
    let count = if full { m } else { m.min(n) };
    let mut residual: Vec<Vec<_>> = (0..n)
        .map(|j| (0..m).map(|i| a.get(i, j).clone()).collect())
        .collect();
    let mut coefficients = Matrix::zeros(count, n);
    let mut order: Vec<_> = (0..n).collect();
    let mut basis = Vec::with_capacity(count);
    let mut squared = Vec::with_capacity(count);
    for k in 0..count {
        run.check()?;
        let mut norm = if k < n {
            norm_squared(&residual[k], run)?
        } else {
            Rational::ZERO
        };
        if pivot && k < n {
            let mut best = k;
            for (j, v) in residual.iter().enumerate().skip(k + 1) {
                run.check()?;
                let candidate = norm_squared(v, run)?;
                if candidate > norm {
                    norm = candidate;
                    best = j;
                }
            }
            residual.swap(k, best);
            order.swap(k, best);
            swap_columns(&mut coefficients, k, best);
        }
        let (u, length) = if norm.is_zero() {
            complement(m, &basis, &squared, run)?
        } else {
            coefficients.set(k, k, Rational::ONE);
            (std::mem::take(&mut residual[k]), norm)
        };
        // Any column left of k has already been reconstructed exactly.
        for (j, v) in residual.iter_mut().enumerate().skip(k + 1) {
            run.check()?;
            let quotient = projection(v, &u, &length, run)?;
            remove(v, &u, &quotient, run)?;
            coefficients.set(k, j, quotient);
        }
        basis.push(u);
        squared.push(length);
    }
    let mut result = Matrix::zeros(m, count);
    for (j, u) in basis.into_iter().enumerate() {
        for (i, value) in u.into_iter().enumerate() {
            result.set(i, j, value);
        }
    }
    Ok(Qr {
        basis: result,
        norms_squared: squared,
        coefficients,
        p: pivot.then(|| permutation(&order)),
    })
}

/// Rational Arnoldi with a deterministic restart on invariant subspaces.
/// A·B = B·K, with orthogonal columns B; Q = B·D⁻¹ and H = D·K·D⁻¹,
/// where D contains the lengths of B. No radicals enter elimination.
pub(crate) fn hessenberg(a: &Matrix, run: &Run) -> Result<Qr, Error> {
    let n = a.rows;
    if (0..n).all(|i| (0..i.saturating_sub(1)).all(|j| a.get(i, j).is_zero())) {
        return Ok(Qr {
            basis: Matrix::identity(n),
            norms_squared: vec![Rational::ONE; n],
            coefficients: a.clone(),
            p: None,
        });
    }
    let symmetric = a.is_symmetric();
    let mut basis = Vec::with_capacity(n);
    let mut squared = Vec::with_capacity(n);
    let mut coefficients = Matrix::zeros(n, n);
    let mut residual = vec![Rational::ZERO; n];
    let mut length = Rational::ZERO;
    for j in 0..n {
        run.check()?;
        if length.is_zero() {
            (residual, length) = complement(n, &basis, &squared, run)?;
        } else {
            coefficients.set(j, j - 1, Rational::ONE);
        }
        let mut next = vec![Rational::ZERO; n];
        for (i, sum) in next.iter_mut().enumerate() {
            for (k, value) in residual.iter().enumerate() {
                if !value.is_zero() && !a.get(i, k).is_zero() {
                    *sum = sum.add(&a.get(i, k).multiply(value, run)?, run)?;
                }
            }
        }
        basis.push(residual);
        squared.push(length);
        // For symmetric A, <B_i,A B_j> = <A B_i,B_j> vanishes for
        // i < j-1 by the earlier Hessenberg columns. The preceding
        // coefficient is determined by the subdiagonal and the norms.
        let start = if symmetric { j.saturating_sub(1) } else { 0 };
        for (i, (column, norm)) in basis.iter().zip(&squared).enumerate().skip(start) {
            let c = if symmetric && i < j {
                coefficients
                    .get(j, i)
                    .multiply(&squared[j], run)?
                    .divide(norm, run)?
            } else {
                projection(&next, column, norm, run)?
            };
            if j + 1 < n {
                remove(&mut next, column, &c, run)?;
            }
            coefficients.set(i, j, c);
        }
        if j + 1 == n {
            break;
        }
        length = norm_squared(&next, run)?;
        residual = next;
    }
    let mut b = Matrix::zeros(n, n);
    for (j, column) in basis.into_iter().enumerate() {
        for (i, value) in column.into_iter().enumerate() {
            b.set(i, j, value);
        }
    }
    Ok(Qr {
        basis: b,
        norms_squared: squared,
        coefficients,
        p: None,
    })
}
