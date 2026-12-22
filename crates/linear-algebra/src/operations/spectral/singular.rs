//! Exact singular vectors from the symmetric Gram matrix. Orthogonalize
//! repeated eigenspaces in their number field, not with approximate dots.

use verin_kernel::{Ctx, Error, Expr, Integer, Rational};
use verin_polynomials::RationalPolynomial;

use super::core::{Spectrum, evaluate};
use super::order::stable_sort;
use crate::exact::{
    orthogonal,
    rational::{self, RationalMatrix as Matrix},
    triangular,
};
use crate::matrix::build;
use crate::operations::rational_expression;

struct Axis {
    square: Expr,
    right: Vec<Expr>,
    left: Option<Vec<Expr>>,
}

pub(crate) struct Singular {
    pub(crate) values: Vec<Expr>,
    pub(crate) u: Vec<Vec<Expr>>,
    pub(crate) v: Vec<Vec<Expr>>,
}

pub(crate) fn transpose(a: &Matrix) -> Matrix {
    let mut t = Matrix::zeros(a.columns, a.rows);
    for i in 0..a.rows {
        for j in 0..a.columns {
            t.set(j, i, a.get(i, j).clone());
        }
    }
    t
}

pub(crate) fn root(ctx: &Ctx<'_>, a: Expr) -> Result<Expr, Error> {
    ctx.power(
        a,
        ctx.rational(Rational::new(
            Integer::ONE,
            Integer::from_i64(2),
            ctx.run(),
        )?)?,
    )
}

fn divide(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    ctx.multiply(a, ctx.power(b, ctx.integer(Integer::from_i64(-1))?)?)
}

fn normalize_rational(ctx: &Ctx<'_>, a: &Matrix, vectors: usize) -> Result<Vec<Vec<Expr>>, Error> {
    let reduction = rational::row_reduce(a, false, ctx.run())?;
    let basis = rational::null_space(&reduction);
    let mut m = Matrix::zeros(a.columns, basis.len());
    for (j, vector) in basis.into_iter().enumerate() {
        for (i, value) in vector.into_iter().enumerate() {
            m.set(i, j, value);
        }
    }
    let qr = orthogonal::qr(&m, false, false, ctx.run())?;
    (0..vectors)
        .map(|j| {
            let norm = root(ctx, rational_expression(ctx, &qr.norms_squared[j])?)?;
            (0..m.rows)
                .map(|i| divide(ctx, rational_expression(ctx, qr.basis.get(i, j))?, norm))
                .collect()
        })
        .collect()
}

pub(crate) fn columns(ctx: &Ctx<'_>, rows: usize, cols: &[Vec<Expr>]) -> Result<Expr, Error> {
    let mut entries = Vec::with_capacity(rows * cols.len());
    for i in 0..rows {
        ctx.check()?;
        for col in cols {
            entries.push(col[i]);
        }
    }
    build(ctx, rows, cols.len(), &entries)
}

/// Distinct eigenspaces of a real symmetric matrix are orthogonal. Only
/// axes in the same eigenspace need Gram–Schmidt, in their residue field.
pub(super) fn symmetric_eigensystem(
    ctx: &Ctx<'_>,
    spectrum: &Spectrum,
) -> Result<(Vec<Expr>, Vec<Vec<Expr>>), Error> {
    let mut values = Vec::with_capacity(spectrum.matrix.rows);
    let mut axes = Vec::with_capacity(spectrum.matrix.rows);
    for factor in &spectrum.factors {
        let directions = factor.orthogonal_axes(ctx, &spectrum.matrix)?;
        for i in 0..factor.degree() {
            let value = factor.eigenvalue(ctx, i)?;
            for (vector, norm) in &directions {
                let length = root(ctx, evaluate(ctx, norm, value)?)?;
                axes.push(
                    vector
                        .iter()
                        .map(|entry| divide(ctx, evaluate(ctx, entry, value)?, length))
                        .collect::<Result<_, _>>()?,
                );
                values.push(value);
            }
        }
    }
    Ok((values, axes))
}

pub(crate) fn positive_definite(ctx: &Ctx<'_>, a: &Matrix) -> Result<bool, Error> {
    if !a.is_symmetric() || (0..a.rows).any(|i| a.get(i, i).signum() <= 0) {
        return Ok(false);
    }
    match triangular::ldl(a.clone(), false, ctx.run()) {
        Ok(factors) => Ok((0..a.rows).all(|i| factors.d.get(i, i).signum() > 0)),
        Err(error) if matches!(error.kind, verin_kernel::ErrorKind::Undefined { .. }) => Ok(false),
        Err(error) => Err(error),
    }
}

impl Singular {
    pub(crate) fn compute(ctx: &Ctx<'_>, a: &Matrix, full: bool) -> Result<Self, Error> {
        // In the positive definite case the eigenvectors are both sets of
        // singular vectors, and the eigenvalues are already singular values.
        if positive_definite(ctx, a)? {
            let (values, axes) = symmetric_eigensystem(ctx, &Spectrum::new(ctx, a.clone())?)?;
            let mut indices: Vec<_> = (0..values.len()).collect();
            stable_sort(&mut indices, &|i, j| {
                verin_algebraic_numbers::compare_real(ctx, values[*j], values[*i])
            })?;
            let values = indices.iter().map(|&i| values[i]).collect();
            let u: Vec<_> = indices.iter().map(|&i| axes[i].clone()).collect();
            return Ok(Self {
                values,
                v: u.clone(),
                u,
            });
        }
        Self::from_gram(ctx, a, full)
    }

    pub(crate) fn from_gram(ctx: &Ctx<'_>, a: &Matrix, full: bool) -> Result<Self, Error> {
        // Work on the smaller Gram matrix; transposing a real matrix
        // interchanges its left and right singular vectors.
        let transposed = transpose(a);
        let (tall, trans) = if a.rows >= a.columns {
            (a, &transposed)
        } else {
            (&transposed, a)
        };
        let (m, n) = (tall.rows, tall.columns);
        let gram = trans.multiply(tall, ctx.run())?;
        let mut axes = Vec::with_capacity(n);
        let zero = ctx.integer(Integer::ZERO)?;
        if (0..n).all(|i| (0..i).all(|j| gram.get(i, j).is_zero())) {
            let one = ctx.integer(Integer::ONE)?;
            for j in 0..n {
                let square = rational_expression(ctx, gram.get(j, j))?;
                let mut right = vec![zero; n];
                right[j] = one;
                let left = if square == zero {
                    None
                } else {
                    let sigma = root(ctx, square)?;
                    Some(
                        (0..m)
                            .map(|i| divide(ctx, rational_expression(ctx, tall.get(i, j))?, sigma))
                            .collect::<Result<_, _>>()?,
                    )
                };
                axes.push(Axis {
                    square,
                    right,
                    left,
                });
            }
        } else {
            let spectrum = Spectrum::new(ctx, gram)?;
            for factor in &spectrum.factors {
                let is_zero = factor.degree() == 1 && factor.polynomial.coefficient(0).is_zero();
                let directions = factor.orthogonal_axes(ctx, &spectrum.matrix)?;
                for index in 0..factor.degree() {
                    let square = factor.eigenvalue(ctx, index)?;
                    for (vector, squared_norm) in &directions {
                        let length = root(ctx, evaluate(ctx, squared_norm, square)?)?;
                        let right = vector
                            .iter()
                            .map(|entry| divide(ctx, evaluate(ctx, entry, square)?, length))
                            .collect::<Result<_, _>>()?;
                        let left = if is_zero {
                            None
                        } else {
                            let denominator = ctx.multiply(length, root(ctx, square)?)?;
                            Some(
                                (0..m)
                                    .map(|i| {
                                        let mut v = RationalPolynomial::zero();
                                        for (j, entry) in vector.iter().enumerate() {
                                            if !tall.get(i, j).is_zero() && !entry.is_zero() {
                                                v = v.add(
                                                    &entry.scale(tall.get(i, j), ctx.run())?,
                                                    ctx.run(),
                                                )?;
                                            }
                                        }
                                        divide(ctx, evaluate(ctx, &v, square)?, denominator)
                                    })
                                    .collect::<Result<_, _>>()?,
                            )
                        };
                        axes.push(Axis {
                            square,
                            right,
                            left,
                        });
                    }
                }
            }
        }
        let mut ordered: Vec<_> = axes.iter().collect();
        stable_sort(&mut ordered, &|a, b| {
            verin_algebraic_numbers::compare_real(ctx, b.square, a.square)
        })?;
        let values = ordered
            .iter()
            .map(|a| root(ctx, a.square))
            .collect::<Result<_, _>>()?;
        let mut u: Vec<_> = ordered.iter().filter_map(|a| a.left.clone()).collect();
        let v = ordered.iter().map(|a| a.right.clone()).collect();
        let left_count = if full { m } else { n };
        if u.len() < left_count {
            // The left zero-singular subspace is ker(Aᵀ), computed independently
            // of any algebraic left vectors already in the range of A.
            u.extend(normalize_rational(ctx, trans, left_count - u.len())?);
        }
        Ok(if a.rows >= a.columns {
            Self { values, u, v }
        } else {
            Self { values, u: v, v: u }
        })
    }
}
