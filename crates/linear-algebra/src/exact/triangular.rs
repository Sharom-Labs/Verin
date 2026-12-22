//! Exact elimination with the row and column transformations retained.

use verin_execution::Run;
use verin_kernel::{Error, ErrorKind, Rational};

use super::rational::RationalMatrix as Matrix;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum LuPivot {
    None,
    Partial,
    Full,
    Rook,
}

pub(crate) struct Lu {
    pub p: Matrix,
    pub l: Matrix,
    pub u: Matrix,
    pub q: Option<Matrix>,
}

pub(crate) struct Ldl {
    pub p: Option<Matrix>,
    pub l: Matrix,
    pub d: Matrix,
}

pub(crate) fn swap_rows(matrix: &mut Matrix, a: usize, b: usize, columns: usize) {
    for col in 0..columns {
        matrix
            .entries
            .swap(a * matrix.columns + col, b * matrix.columns + col);
    }
}

pub(crate) fn swap_columns(matrix: &mut Matrix, a: usize, b: usize) {
    for row in 0..matrix.rows {
        matrix
            .entries
            .swap(row * matrix.columns + a, row * matrix.columns + b);
    }
}

// This orientation undoes the row permutation of the working matrix.
pub(crate) fn permutation(order: &[usize]) -> Matrix {
    let mut p = Matrix::zeros(order.len(), order.len());
    for (i, &original) in order.iter().enumerate() {
        p.set(original, i, Rational::ONE);
    }
    p
}

fn undefined(message: &str) -> Error {
    Error::new(ErrorKind::Undefined { condition: None }, message)
}

fn greatest(
    a: &Matrix,
    mut best: (usize, usize),
    indices: impl Iterator<Item = (usize, usize)>,
    run: &Run,
) -> Result<(usize, usize), Error> {
    let mut magnitude = a.get(best.0, best.1).abs();
    for (i, j) in indices {
        run.check()?;
        let candidate = a.get(i, j).abs();
        if candidate > magnitude {
            magnitude = candidate;
            best = (i, j);
        }
    }
    Ok(best)
}

fn lu_pivot(a: &Matrix, k: usize, style: LuPivot, run: &Run) -> Result<(usize, usize), Error> {
    let column = |(i, j)| greatest(a, (i, j), (k..a.rows).map(|r| (r, j)), run);
    let full = || {
        greatest(
            a,
            (k, k),
            (k..a.rows).flat_map(|i| (k..a.columns).map(move |j| (i, j))),
            run,
        )
    };
    match style {
        LuPivot::None => Ok((k, k)),
        LuPivot::Partial => column((k, k)),
        LuPivot::Full => full(),
        LuPivot::Rook => {
            let mut best = column((k, k))?;
            if a.get(best.0, best.1).is_zero() {
                return full();
            }
            // Moving only to strictly larger entries makes ties stationary.
            loop {
                let (i, j) = best;
                let row = greatest(a, best, (k..a.columns).map(|c| (i, c)), run)?;
                best = column(row)?;
                if best == (i, j) {
                    return Ok(best);
                }
            }
        }
    }
}

pub(crate) fn lu(mut u: Matrix, style: LuPivot, run: &Run) -> Result<Lu, Error> {
    let (m, n) = (u.rows, u.columns);
    let mut l = Matrix::identity(m);
    let mut rows: Vec<_> = (0..m).collect();
    let mut columns: Vec<_> = (0..n).collect();
    for k in 0..m.min(n) {
        run.check()?;
        let (r, c) = lu_pivot(&u, k, style, run)?;
        if u.get(r, c).is_zero() {
            if (k + 1..m).any(|i| !u.get(i, k).is_zero()) {
                return Err(undefined(
                    "LU needs a row swap at a zero pivot; use pivoting=\"partial\"",
                ));
            }
            continue;
        }
        swap_rows(&mut u, r, k, n);
        swap_rows(&mut l, r, k, k);
        rows.swap(r, k);
        swap_columns(&mut u, c, k);
        columns.swap(c, k);
        let pivot = u.get(k, k).clone();
        for i in k + 1..m {
            run.check()?;
            if u.get(i, k).is_zero() {
                continue;
            }
            let multiplier = u.get(i, k).divide(&pivot, run)?;
            u.set(i, k, Rational::ZERO);
            for j in k + 1..n {
                let product = multiplier.multiply(u.get(k, j), run)?;
                u.set(i, j, u.get(i, j).subtract(&product, run)?);
            }
            l.set(i, k, multiplier);
        }
    }
    let q = matches!(style, LuPivot::Full | LuPivot::Rook).then(|| {
        let mut q = Matrix::zeros(n, n);
        for (i, original) in columns.into_iter().enumerate() {
            q.set(i, original, Rational::ONE);
        }
        q
    });
    Ok(Lu {
        p: permutation(&rows),
        l,
        u,
        q,
    })
}

fn symmetric_swap(
    a: &mut Matrix,
    l: &mut Matrix,
    order: &mut [usize],
    i: usize,
    j: usize,
    k: usize,
) {
    let n = a.columns;
    swap_rows(a, i, j, n);
    swap_columns(a, i, j);
    swap_rows(l, i, j, k);
    order.swap(i, j);
}

pub(crate) fn ldl(mut a: Matrix, pivot: bool, run: &Run) -> Result<Ldl, Error> {
    let n = a.rows;
    for i in 0..n {
        run.check()?;
        if (0..i).any(|j| a.get(i, j) != a.get(j, i)) {
            return Err(undefined("LDL requires a symmetric matrix"));
        }
    }
    let mut l = Matrix::identity(n);
    let mut d = Matrix::zeros(n, n);
    let mut order: Vec<_> = (0..n).collect();
    let mut k = 0;
    while k < n {
        run.check()?;
        if pivot {
            let (i, _) = greatest(&a, (k, k), (k..n).map(|i| (i, i)), run)?;
            symmetric_swap(&mut a, &mut l, &mut order, i, k, k);
            if a.get(k, k).is_zero() {
                let (i, j) = greatest(
                    &a,
                    (k, k),
                    (k..n).flat_map(|i| (i + 1..n).map(move |j| (i, j))),
                    run,
                )?;
                if a.get(i, j).is_zero() {
                    break;
                }
                symmetric_swap(&mut a, &mut l, &mut order, i, k, k);
                symmetric_swap(&mut a, &mut l, &mut order, j, k + 1, k);
                ldl_pair(&mut a, &mut l, &mut d, k, run)?;
                k += 2;
                continue;
            }
        }
        let scale = a.get(k, k).clone();
        if scale.is_zero() {
            if (k + 1..n).any(|i| !a.get(i, k).is_zero()) {
                return Err(undefined(
                    "LDL needs a symmetric pivot at a zero diagonal; use pivoting=\"full\"",
                ));
            }
        } else {
            for i in k + 1..n {
                run.check()?;
                let multiplier = a.get(i, k).divide(&scale, run)?;
                for j in i..n {
                    let product = multiplier.multiply(a.get(j, k), run)?;
                    let entry = a.get(i, j).subtract(&product, run)?;
                    a.set(i, j, entry.clone());
                    a.set(j, i, entry);
                }
                l.set(i, k, multiplier);
            }
        }
        d.set(k, k, scale);
        k += 1;
    }
    Ok(Ldl {
        p: pivot.then(|| permutation(&order)),
        l,
        d,
    })
}

// The remaining diagonal is zero. The chosen block is [[0,b],[b,0]],
// so its inverse simply swaps and scales the two multiplier components.
fn ldl_pair(
    a: &mut Matrix,
    l: &mut Matrix,
    d: &mut Matrix,
    k: usize,
    run: &Run,
) -> Result<(), Error> {
    let b = a.get(k, k + 1).clone();
    d.set(k, k + 1, b.clone());
    d.set(k + 1, k, b.clone());
    for i in k + 2..a.rows {
        run.check()?;
        let x = a.get(i, k + 1).divide(&b, run)?;
        let y = a.get(i, k).divide(&b, run)?;
        for j in i..a.rows {
            let product = x
                .multiply(a.get(j, k), run)?
                .add(&y.multiply(a.get(j, k + 1), run)?, run)?;
            let entry = a.get(i, j).subtract(&product, run)?;
            a.set(i, j, entry.clone());
            a.set(j, i, entry);
        }
        l.set(i, k, x);
        l.set(i, k + 1, y);
    }
    Ok(())
}
