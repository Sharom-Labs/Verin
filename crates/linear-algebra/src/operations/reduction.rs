//! `row_reduce`, `pivot_columns`, `rank`, and `null_space`, from one
//! elimination: exact over the rationals for numbers-only matrices, over
//! rational functions otherwise (guarded by its symbolic pivots).

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, Value};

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
use crate::symbolic::reduction_cases::{conjunction, reduce_cases};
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

    /// The null space basis, represented by standard-frame vectors.
    pub(crate) fn null_space(&self, ctx: &Ctx<'_>) -> Result<Vec<Expr>, Error> {
        let mut basis = Vec::new();
        match self {
            Reduced::Exact(reduction) => {
                for vector in null_space(reduction) {
                    let mut entries = Vec::with_capacity(vector.len());
                    for value in &vector {
                        entries.push(rational_expression(ctx, value)?);
                    }
                    basis.push(crate::geometry::vector(ctx, &entries)?);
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
                    basis.push(crate::geometry::vector(ctx, &entries)?);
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
        Some(matrix) => reduce_rational(ctx, &matrix, with_transform)?,
        None => match crate::domain::compute::row_reduce(ctx, dense)? {
            Some(reduction) => Reduced::Symbolic(reduction),
            None => fallback(ctx, dense)?,
        },
    })
}

fn reduce_rational(
    ctx: &Ctx<'_>,
    matrix: &RationalMatrix,
    with_transform: bool,
) -> Result<Reduced, Error> {
    // A square matrix of full rank reduces to the identity. Below the
    // modular reduction cutoff, prove that with a rank-only image. Above
    // it, the reduction already uses a modular image and the preliminary
    // rank pass would repeat the work on every deficient matrix.
    if !with_transform
        && matrix.rows == matrix.columns
        && matrix.rows < modular_reduction::MINIMUM_SIZE
        && full_rank_modulo_prime(ctx, matrix)?
    {
        return Ok(Reduced::Exact(Reduction {
            reduced: RationalMatrix::identity(matrix.rows),
            pivots: (0..matrix.rows).collect(),
            transform: None,
        }));
    }
    if !with_transform
        && matrix.rows.min(matrix.columns) >= modular_reduction::MINIMUM_SIZE
        && let Some(reduction) = modular_reduction::try_reduce(matrix, ctx.run())?
    {
        return Ok(Reduced::Exact(reduction));
    }
    Ok(Reduced::Exact(row_reduce(
        matrix,
        with_transform,
        ctx.run(),
    )?))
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
    use super::parameter_cases::row_reduction;
    if let Some(Value::Expr(result)) =
        crate::matrix::strict::dispatch(ctx, "row_reduce", arguments)?
    {
        let Some(Value::List(pivots)) =
            crate::matrix::strict::dispatch(ctx, "pivot_columns", arguments)?
        else {
            return Err(super::invalid(
                "entry_domain",
                "the matrix ring did not provide pivot columns",
            ));
        };
        let pivots = pivots
            .iter()
            .map(|value| super::size(std::slice::from_ref(value), 0, "pivot"))
            .collect::<Result<Vec<_>, _>>()?;
        let (result, guards) = crate::matrix::split_guards(ctx, result)?;
        return row_reduction(ctx, result, &pivots, &guards).map(Value::Expr);
    }
    let (dense, guards) = matrix_argument(ctx, "row_reduce", arguments, 0)?;
    let reduced = if let Some(a) = rational_matrix(ctx, &dense)? {
        reduce_rational(ctx, &a, ctx.recording())?
    } else if let Some(reduction) = crate::domain::compute::gaussian_row_reduce(ctx, &dense)? {
        Reduced::Symbolic(reduction)
    } else {
        return super::parameter_cases::defer(ctx, "row_reduce", arguments).map(Value::Expr);
    };
    let result = reduced.reduced(ctx)?;
    let output = Value::Expr(row_reduction(ctx, result, reduced.pivots(), &guards)?);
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

pub(crate) fn row_reduction_cases(
    ctx: &Ctx<'_>,
    arguments: &[Value],
    take: usize,
) -> Result<Expr, Error> {
    let (dense, guards) = matrix_argument(ctx, "row_reduce", arguments, 0)?;
    let cases = reduce_cases(ctx, &dense, &guards, take)?;
    let mut results = Vec::with_capacity(cases.len());
    for case in cases {
        let reduced = Reduced::Symbolic(case);
        results.push(super::parameter_cases::row_reduction(
            ctx,
            reduced.reduced(ctx)?,
            reduced.pivots(),
            reduced.guards(),
        )?);
    }
    super::parameter_cases::join_as(ctx, "row_reduction_cases", &results)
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
    if let Some(Value::Integer(rank)) = crate::matrix::strict::dispatch(ctx, "rank", arguments)? {
        return Ok(Value::Expr(ctx.integer(rank)?));
    }
    let (dense, guards) = matrix_argument(ctx, "rank", arguments, 0)?;
    let full = dense.rows.min(dense.columns);
    if let Some(matrix) = rational_matrix(ctx, &dense)? {
        let rank = if full >= crate::exact::rational::MULTIMODULAR_RANK_MINIMUM_SIZE {
            crate::exact::rational::rank_multimodular(&matrix, ctx.run())?
        } else if full_rank_modulo_prime(ctx, &matrix)? {
            full
        } else {
            row_reduce(&matrix, false, ctx.run())?.pivots.len()
        };
        return Ok(Value::Expr(with_guards(
            ctx,
            integer(ctx, rank as i64)?,
            &guards,
        )?));
    }
    if let Some(reduced) = crate::domain::compute::gaussian_row_reduce(ctx, &dense)? {
        return Ok(Value::Expr(with_guards(
            ctx,
            integer(ctx, reduced.pivots.len() as i64)?,
            &guards,
        )?));
    }
    let cases = reduce_cases(ctx, &dense, &guards, usize::MAX)?;
    if let [only] = cases.as_slice() {
        return Ok(Value::Expr(with_guards(
            ctx,
            integer(ctx, only.pivots.len() as i64)?,
            &only.guards,
        )?));
    }
    let mut ranks = Vec::with_capacity(cases.len() * 2);
    for case in cases {
        ranks.push(integer(ctx, case.pivots.len() as i64)?);
        ranks.push(conjunction(ctx, &case.guards)?);
    }
    Ok(Value::Expr(ctx.construct_builtin(F::Piecewise, &ranks)?))
}

pub(crate) fn null_space_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    use super::parameter_cases::subspace;
    let matrix = expression("null_space", arguments, 0)?;
    if let Some(Value::List(vectors)) =
        crate::matrix::strict::dispatch(ctx, "null_space", arguments)?
    {
        let (_, mut guards) = crate::matrix::split_guards(ctx, ctx.force(matrix)?)?;
        let vectors = vectors
            .iter()
            .map(|v| {
                let e = expression("null_space", std::slice::from_ref(v), 0)?;
                let (body, entry_guards) = crate::matrix::split_guards(ctx, e)?;
                guards.extend(entry_guards);
                Ok(body)
            })
            .collect::<Result<Vec<_>, Error>>()?;
        return Ok(Value::Expr(subspace(ctx, matrix, &vectors, &guards)?));
    }
    let (dense, guards) = matrix_argument(ctx, "null_space", arguments, 0)?;
    let reduced = if let Some(a) = rational_matrix(ctx, &dense)? {
        Some(reduce_rational(ctx, &a, false)?)
    } else {
        crate::domain::compute::gaussian_row_reduce(ctx, &dense)?.map(Reduced::Symbolic)
    };
    if let Some(reduced) = reduced {
        let vectors = reduced.null_space(ctx)?;
        let result = Value::Expr(subspace(ctx, matrix, &vectors, &guards)?);
        crate::certificates::record(
            ctx,
            "null_space",
            arguments,
            &result,
            "kernel_vectors",
            || {
                let mut payload = vec![matrix];
                for &vector in &vectors {
                    payload.push(with_guards(ctx, vector, &guards)?);
                }
                Ok(payload)
            },
        )?;
        return Ok(result);
    }
    super::parameter_cases::defer(ctx, "null_space", arguments).map(Value::Expr)
}

pub(crate) fn null_space_cases(
    ctx: &Ctx<'_>,
    arguments: &[Value],
    take: usize,
) -> Result<Expr, Error> {
    use super::parameter_cases::{join, subspace};
    let matrix = expression("null_space", arguments, 0)?;
    let (dense, guards) = matrix_argument(ctx, "null_space", arguments, 0)?;
    let cases = reduce_cases(ctx, &dense, &guards, take)?;
    let mut spaces = Vec::with_capacity(cases.len());
    for case in cases {
        let reduced = Reduced::Symbolic(case);
        let vectors = reduced.null_space(ctx)?;
        spaces.push(subspace(ctx, matrix, &vectors, reduced.guards())?);
    }
    join(ctx, &spaces)
}
