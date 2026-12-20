//! `row_reduce`, `pivot_columns`, `rank`, and `null_space`, from one
//! elimination: exact over the rationals for numbers-only matrices, over
//! rational functions otherwise (guarded by its symbolic pivots).

use verin_kernel::{Ctx, Error, Expr, Integer, Value};

use super::{
    expression, from_rational, integer_value, matrix_argument, rational_expression, rational_matrix,
};
use crate::exact::modular::{ModularMatrix, reduce as modular_reduce};
use crate::exact::rational::{
    RationalMatrix, Reduction, clear_denominators, modular_reduction, null_space, row_reduce,
};
use crate::matrix::{Dense, build, with_guards};
use crate::symbolic::berkowitz::{characteristic_coefficients, determinant_from};
use crate::symbolic::elimination::{SymbolicReduction, row_reduce as symbolic_row_reduce};
use crate::symbolic::{integer, is_zero, negate, nonzero_condition};

/// A prime below `2^63` for the modular rank bound (`2^61 − 1`).
const RANK_PRIME: u64 = (1 << 61) - 1;

pub(crate) enum Reduced {
    Exact(Reduction),
    Symbolic(SymbolicReduction),
}

impl Reduced {
    pub(crate) fn pivots(&self) -> &[usize] {
        match self {
            Reduced::Exact(reduction) => &reduction.pivots,
            Reduced::Symbolic(reduction) => &reduction.pivots,
        }
    }

    pub(crate) fn guards(&self) -> &[Expr] {
        match self {
            Reduced::Exact(_) => &[],
            Reduced::Symbolic(reduction) => &reduction.guards,
        }
    }

    /// The reduced matrix as an expression (without guards).
    pub(crate) fn reduced(&self, ctx: &Ctx<'_>) -> Result<Expr, Error> {
        match self {
            Reduced::Exact(reduction) => from_rational(ctx, &reduction.reduced),
            Reduced::Symbolic(reduction) => {
                build(ctx, reduction.rows, reduction.columns, &reduction.reduced)
            }
        }
    }

    /// The null space basis, each vector an `n × 1` matrix.
    pub(crate) fn null_space(&self, ctx: &Ctx<'_>) -> Result<Vec<Expr>, Error> {
        let mut basis = Vec::new();
        match self {
            Reduced::Exact(reduction) => {
                for vector in null_space(reduction) {
                    let mut entries = Vec::with_capacity(vector.len());
                    for value in &vector {
                        entries.push(rational_expression(ctx, value)?);
                    }
                    basis.push(build(ctx, entries.len(), 1, &entries)?);
                }
            }
            Reduced::Symbolic(reduction) => {
                let columns = reduction.columns;
                for free in 0..columns {
                    if reduction.pivots.contains(&free) {
                        continue;
                    }
                    let mut entries = vec![integer(ctx, 0)?; columns];
                    entries[free] = integer(ctx, 1)?;
                    for (row, &pivot) in reduction.pivots.iter().enumerate() {
                        entries[pivot] = negate(ctx, reduction.at(row, free))?;
                    }
                    basis.push(build(ctx, columns, 1, &entries)?);
                }
            }
        }
        Ok(basis)
    }
}

/// Eliminates `dense`, with the transform for numbers-only matrices when
/// `with_transform`.
pub(crate) fn reduce(ctx: &Ctx<'_>, dense: &Dense, with_transform: bool) -> Result<Reduced, Error> {
    Ok(match rational_matrix(ctx, dense)? {
        Some(matrix) => {
            // A square matrix of full rank reduces to the identity; the rank
            // modulo a prime is a lower bound, so a full one decides it.
            if matrix.rows == matrix.columns
                && !with_transform
                && full_rank_modulo_prime(ctx, &matrix)?
            {
                return Ok(Reduced::Exact(Reduction {
                    reduced: RationalMatrix::identity(matrix.rows),
                    pivots: (0..matrix.rows).collect(),
                    transform: None,
                }));
            }
            if !with_transform
                && matrix.rows.min(matrix.columns) >= modular_reduction::MINIMUM_SIZE
                && let Some(reduction) = modular_reduction::try_reduce(&matrix, ctx.run())?
            {
                return Ok(Reduced::Exact(reduction));
            }
            Reduced::Exact(row_reduce(&matrix, with_transform, ctx.run())?)
        }
        None => match crate::domain::compute::row_reduce(ctx, dense)? {
            Some(reduction) => Reduced::Symbolic(reduction),
            None => fallback(ctx, dense)?,
        },
    })
}

/// The expression path, for entries outside the entry domain.
fn fallback(ctx: &Ctx<'_>, dense: &Dense) -> Result<Reduced, Error> {
    Ok(match full_rank(ctx, dense)? {
        Some(reduction) => Reduced::Symbolic(reduction),
        None => Reduced::Symbolic(symbolic_row_reduce(
            ctx,
            dense.rows,
            dense.columns,
            &dense.entries,
        )?),
    })
}

/// A square symbolic matrix whose determinant is not identically zero
/// reduces to the identity exactly where the determinant is nonzero: one
/// guard, instead of one per pivot of a general elimination.
fn full_rank(ctx: &Ctx<'_>, dense: &Dense) -> Result<Option<SymbolicReduction>, Error> {
    if !dense.is_square() || dense.rows == 0 {
        return Ok(None);
    }
    let n = dense.rows;
    let coefficients = characteristic_coefficients(ctx, n, &dense.entries)?;
    let determinant = determinant_from(ctx, n, &coefficients)?;
    if is_zero(ctx, determinant)? {
        return Ok(None);
    }
    let (zero, one) = (integer(ctx, 0)?, integer(ctx, 1)?);
    let mut reduced = vec![zero; n * n];
    for index in 0..n {
        reduced[index * n + index] = one;
    }
    Ok(Some(SymbolicReduction {
        rows: n,
        columns: n,
        reduced,
        pivots: (0..n).collect(),
        guards: nonzero_condition(ctx, determinant)?.into_iter().collect(),
    }))
}

pub(crate) fn row_reduce_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let (dense, mut guards) = matrix_argument(ctx, "row_reduce", arguments, 0)?;
    let reduced = reduce(ctx, &dense, ctx.recording())?;
    guards.extend_from_slice(reduced.guards());
    let result = reduced.reduced(ctx)?;
    let output = Value::Expr(with_guards(ctx, result, &guards)?);
    let matrix = expression("row_reduce", arguments, 0)?;
    crate::certificates::record(
        ctx,
        "row_reduce",
        arguments,
        &output,
        "row_reduction",
        || {
            let mut payload = vec![matrix, result];
            if let Reduced::Exact(Reduction {
                transform: Some(transform),
                ..
            }) = &reduced
            {
                payload.push(from_rational(ctx, transform)?);
            }
            Ok(payload)
        },
    )?;
    Ok(output)
}

pub(crate) fn pivot_columns_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let (dense, _) = matrix_argument(ctx, "pivot_columns", arguments, 0)?;
    let reduced = reduce(ctx, &dense, false)?;
    Ok(Value::List(
        reduced
            .pivots()
            .iter()
            .map(|&pivot| integer_value(pivot))
            .collect(),
    ))
}

/// Whether the rank modulo a large prime is already the largest possible
/// (the modular rank is a lower bound of the rational rank).
pub(crate) fn full_rank_modulo_prime(
    ctx: &Ctx<'_>,
    matrix: &RationalMatrix,
) -> Result<bool, Error> {
    let Some(modulus) = verin_number_theory::Modulus::new(RANK_PRIME) else {
        return Ok(false);
    };
    let (integers, _) = clear_denominators(matrix, ctx.run())?;
    let reduced = ModularMatrix::reduce(matrix.rows, matrix.columns, &integers, &modulus);
    Ok(modular_reduce(&reduced, &modulus).rank == matrix.rows.min(matrix.columns))
}

/// For numbers-only matrices a full rank modulo a prime needs no rational
/// elimination.
pub(crate) fn rank_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let (dense, _) = matrix_argument(ctx, "rank", arguments, 0)?;
    let full = dense.rows.min(dense.columns);
    if let Some(matrix) = rational_matrix(ctx, &dense)? {
        let rank = if full >= crate::exact::rational::MULTIMODULAR_RANK_MINIMUM_SIZE {
            crate::exact::rational::rank_multimodular(&matrix, ctx.run())?
        } else if full_rank_modulo_prime(ctx, &matrix)? {
            full
        } else {
            row_reduce(&matrix, false, ctx.run())?.pivots.len()
        };
        return Ok(integer_value(rank));
    }
    let reduced = reduce(ctx, &dense, false)?;
    Ok(Value::Integer(Integer::from_i64(
        reduced.pivots().len() as i64
    )))
}

pub(crate) fn null_space_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let (dense, mut guards) = matrix_argument(ctx, "null_space", arguments, 0)?;
    let reduced = reduce(ctx, &dense, false)?;
    guards.extend_from_slice(reduced.guards());
    let mut vectors = Vec::new();
    for vector in reduced.null_space(ctx)? {
        vectors.push(with_guards(ctx, vector, &guards)?);
    }
    let matrix = expression("null_space", arguments, 0)?;
    let output = Value::List(vectors.iter().map(|&v| Value::Expr(v)).collect());
    crate::certificates::record(
        ctx,
        "null_space",
        arguments,
        &output,
        "kernel_vectors",
        || {
            let mut payload = vec![matrix];
            payload.extend_from_slice(&vectors);
            Ok(payload)
        },
    )?;
    Ok(output)
}
