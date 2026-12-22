//! Orthogonalization of a nested flag of invariant subspaces. A complex
//! Jordan chain supplies a flag one vector at a time; a real form takes
//! the real and imaginary parts together at each conjugate-chain step.

use verin_kernel::{Ctx, Error, Expr, Integer, Rational};

use super::core::evaluate;
use super::order::{component, conjugate_root, subtract};
use super::singular::{columns, symmetric_eigensystem};
use super::with_spectrum;
use crate::matrix::build;
use crate::operations::rational_expression;

struct Vector {
    v: Vec<Expr>,
    conjugate: Vec<Expr>,
}

fn dot(ctx: &Ctx<'_>, a: &[Expr], b: &[Expr]) -> Result<Expr, Error> {
    let mut sum = ctx.integer(Integer::ZERO)?;
    for (&x, &y) in a.iter().zip(b) {
        sum = ctx.add(sum, ctx.multiply(x, y)?)?;
    }
    Ok(sum)
}

fn orthogonalize(ctx: &Ctx<'_>, mut candidate: Vector, basis: &[Vector]) -> Result<Vector, Error> {
    for q in basis {
        ctx.check()?;
        let scale = dot(ctx, &q.conjugate, &candidate.v)?;
        let conjugate_scale = dot(ctx, &q.v, &candidate.conjugate)?;
        for i in 0..candidate.v.len() {
            candidate.v[i] = subtract(ctx, candidate.v[i], ctx.multiply(scale, q.v[i])?)?;
            candidate.conjugate[i] = subtract(
                ctx,
                candidate.conjugate[i],
                ctx.multiply(conjugate_scale, q.conjugate[i])?,
            )?;
        }
    }
    // Each prefix of the input basis is independent; this norm is positive
    // even when structural simplification cannot establish that fact.
    let inverse = ctx.power(
        dot(ctx, &candidate.v, &candidate.conjugate)?,
        ctx.rational(Rational::new(
            Integer::from_i64(-1),
            Integer::from_i64(2),
            ctx.run(),
        )?)?,
    )?;
    for value in candidate.v.iter_mut().chain(&mut candidate.conjugate) {
        *value = ctx.multiply(*value, inverse)?;
    }
    Ok(candidate)
}

pub(crate) fn decompose(ctx: &Ctx<'_>, matrix: Expr, real: bool) -> Result<[Expr; 2], Error> {
    with_spectrum(ctx, matrix, "decomposition", |ctx, s| {
        let n = s.matrix.rows;
        let zero = ctx.integer(Integer::ZERO)?;
        if s.matrix.is_symmetric() {
            let (values, axes) = symmetric_eigensystem(ctx, s)?;
            let mut diagonal = vec![zero; n * n];
            for (i, value) in values.into_iter().enumerate() {
                diagonal[i * n + i] = value;
            }
            return Ok([columns(ctx, n, &axes)?, build(ctx, n, n, &diagonal)?]);
        }
        let mut q = Vec::with_capacity(n);
        let mut limit = Vec::with_capacity(n);
        let mut diagonal = Vec::with_capacity(n);
        for factor in &s.factors {
            let real_count =
                verin_algebraic_numbers::real_embedding_count(ctx, &factor.polynomial)?;
            let chains = factor.chains(ctx, &s.matrix, true)?;
            for i in 0..factor.degree() {
                let pair = real && i >= real_count;
                if pair && (i - real_count) % 2 == 1 {
                    continue;
                }
                let lambda = factor.eigenvalue(ctx, i)?;
                let other = conjugate_root(ctx, factor, real_count, i, lambda)?;
                for chain in &chains {
                    for direction in chain {
                        let v = direction
                            .iter()
                            .map(|p| evaluate(ctx, p, lambda))
                            .collect::<Result<Vec<_>, _>>()?;
                        let w = if lambda == other {
                            v.clone()
                        } else {
                            direction
                                .iter()
                                .map(|p| evaluate(ctx, p, other))
                                .collect::<Result<Vec<_>, _>>()?
                        };
                        if pair {
                            let end = q.len() + 1;
                            for imaginary in [false, true] {
                                let v = v
                                    .iter()
                                    .zip(&w)
                                    .map(|(&v, &w)| component(ctx, v, w, imaginary))
                                    .collect::<Result<Vec<_>, _>>()?;
                                q.push(orthogonalize(
                                    ctx,
                                    Vector {
                                        conjugate: v.clone(),
                                        v,
                                    },
                                    &q,
                                )?);
                                limit.push(end);
                                diagonal.push(None);
                            }
                        } else {
                            limit.push(q.len());
                            diagonal.push(Some(lambda));
                            q.push(orthogonalize(ctx, Vector { v, conjugate: w }, &q)?);
                        }
                    }
                }
            }
        }
        if q.len() != n {
            return Err(super::internal("incomplete Schur basis"));
        }
        let mut t = vec![zero; n * n];
        for (column, direction) in q.iter().enumerate() {
            ctx.check()?;
            let av = (0..n)
                .map(|i| {
                    let mut sum = zero;
                    for (k, &v) in direction.v.iter().enumerate() {
                        if !s.matrix.get(i, k).is_zero() {
                            sum = ctx.add(
                                sum,
                                ctx.multiply(v, rational_expression(ctx, s.matrix.get(i, k))?)?,
                            )?;
                        }
                    }
                    Ok(sum)
                })
                .collect::<Result<Vec<_>, Error>>()?;
            for row in 0..=limit[column] {
                t[row * n + column] = if row == column {
                    if let Some(lambda) = diagonal[column] {
                        lambda
                    } else {
                        dot(ctx, &q[row].conjugate, &av)?
                    }
                } else {
                    dot(ctx, &q[row].conjugate, &av)?
                };
            }
        }
        let vectors = q.into_iter().map(|vector| vector.v).collect::<Vec<_>>();
        Ok([columns(ctx, n, &vectors)?, build(ctx, n, n, &t)?])
    })
}
