//! `linear_solve(matrix, right_side)`: every solution of `A·x = b`.
//!
//! - A unique solution is returned as a matrix with `right_side`'s shape
//!   (guarded by `determinant ≠ 0` for a symbolic square system).
//! - A family is returned with one fresh parameter per free variable and
//!   right-side column: free variables equal their parameters, pivot
//!   variables are solved for.
//! - No solution (a pivot in the right side's columns) raises `Undefined`.
//!
//! Square symbolic systems with a nonzero determinant use the
//! Cayley-Hamilton adjugate, like `inverse`; everything else eliminates the
//! augmented matrix `[A | b]`.

use verin_kernel::{Ctx, Error, ErrorKind, Expr, Value};

use super::reduction::{Reduced, reduce};
use super::{elimination_argument, from_rational, rational_matrix};
use crate::domain::compute::Square;
use crate::matrix::{Dense, build, read_dense, split_guards, with_guards};
use crate::symbolic::berkowitz::{
    cayley_hamilton_cofactor, characteristic_coefficients, determinant_from,
};
use crate::symbolic::{cancel, divide, dot, integer, is_zero, negate, nonzero_condition, subtract};

pub(crate) fn linear_solve_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    if let Some(v) = crate::deferred::shortcut(ctx, "linear_solve", arguments)? {
        return Ok(Value::Expr(v));
    }
    let (matrix, mut guards) = elimination_argument(ctx, "linear_solve", arguments, 0)?;
    let (right, right_guards) = elimination_argument(ctx, "linear_solve", arguments, 1)?;
    guards.extend(right_guards);
    if matrix.rows != right.rows {
        return Err(Error::new(
            ErrorKind::ShapeMismatch,
            format!(
                "the right side has {} rows, but the matrix has {}",
                right.rows, matrix.rows
            ),
        ));
    }
    let (solution, added) = solve(ctx, &matrix, &right)?;
    guards.extend(added);
    if matrix
        .entries
        .iter()
        .chain(&right.entries)
        .any(|&entry| crate::symbolic::is_number(ctx, entry) != Ok(true))
    {
        let (bare, _) = split_guards(ctx, solution)?;
        let solved = read_dense(ctx, "linear_solve", bare)?;
        super::keep_entry_domains(ctx, &matrix, &solved.entries, &mut guards)?;
        super::keep_entry_domains(ctx, &right, &solved.entries, &mut guards)?;
    }
    let solution = with_guards(ctx, solution, &guards)?;
    let output = Value::Expr(solution);
    let (a, b) = (
        super::expression("linear_solve", arguments, 0)?,
        super::expression("linear_solve", arguments, 1)?,
    );
    crate::certificates::record(
        ctx,
        "linear_solve",
        arguments,
        &output,
        "linear_solution",
        || Ok(vec![a, b, solution]),
    )?;
    Ok(output)
}

fn solve(ctx: &Ctx<'_>, matrix: &Dense, right: &Dense) -> Result<(Expr, Vec<Expr>), Error> {
    if !matrix.is_square() {
        return augmented(ctx, matrix, right);
    }
    if let Some(matrix) = rational_matrix(ctx, matrix)? {
        if matrix.rows >= crate::exact::rational::MULTIMODULAR_SOLVE_MINIMUM_SIZE
            && let Some(right) = rational_matrix(ctx, right)?
            && let Some(solution) =
                crate::exact::rational::solve_multimodular(&matrix, &right, ctx.run())?
        {
            return Ok((from_rational(ctx, &solution)?, Vec::new()));
        }
    } else {
        let n = matrix.rows;
        match crate::domain::compute::solve_square(ctx, matrix, &right.entries, right.columns)? {
            Square::Solved((entries, guards)) => {
                return Ok((build(ctx, n, right.columns, &entries)?, guards));
            }
            Square::Singular => return augmented(ctx, matrix, right),
            Square::Outside => {}
        }
        return super::inverse::with_symbolic_budget(ctx, |ctx| {
            if let Some(result) = solve_fractions(ctx, matrix, right)? {
                return Ok(result);
            }
            expression_solve(ctx, matrix, right)
        });
    }
    augmented(ctx, matrix, right)
}

fn solve_fractions(
    ctx: &Ctx<'_>,
    matrix: &Dense,
    right: &Dense,
) -> Result<Option<(Expr, Vec<Expr>)>, Error> {
    let Some((left, right, mut guards)) = crate::domain::clear_rows::clear(ctx, matrix, right)?
    else {
        return Ok(None);
    };
    let (value, more) =
        match crate::domain::compute::solve_cleared(ctx, &left, &right.entries, right.columns)? {
            Square::Solved((entries, guards)) => {
                (build(ctx, left.rows, right.columns, &entries)?, guards)
            }
            Square::Singular => augmented(ctx, &left, &right)?,
            Square::Outside => return Ok(None),
        };
    guards.extend(more);
    Ok(Some((value, guards)))
}

fn expression_solve(
    ctx: &Ctx<'_>,
    matrix: &Dense,
    right: &Dense,
) -> Result<(Expr, Vec<Expr>), Error> {
    let n = matrix.rows;
    let coefficients = characteristic_coefficients(ctx, n, &matrix.entries)?;
    let determinant = determinant_from(ctx, n, &coefficients)?;
    if super::inverse::determinant_is_zero(ctx, determinant)? {
        return augmented(ctx, matrix, right);
    }
    let cofactor = cayley_hamilton_cofactor(ctx, n, &matrix.entries, &coefficients)?;
    let scale = negate(ctx, coefficients[n])?;
    let width = right.columns;
    let mut entries = Vec::with_capacity(n * width);
    let mut guards: Vec<_> = nonzero_condition(ctx, determinant)?.into_iter().collect();
    for row in 0..n {
        for column in 0..width {
            ctx.check()?;
            let numerator = dot(ctx, &cofactor, n, row, &right.entries, width, column)?;
            let (value, more) = cancel(ctx, divide(ctx, numerator, scale)?)?;
            entries.push(value);
            guards.extend(more);
        }
    }
    Ok((build(ctx, n, width, &entries)?, guards))
}

/// Eliminates `[A | b]` and reads off the general solution.
fn augmented(ctx: &Ctx<'_>, matrix: &Dense, right: &Dense) -> Result<(Expr, Vec<Expr>), Error> {
    let (n, width) = (matrix.columns, right.columns);
    let total = n + width;
    let mut entries = Vec::with_capacity(matrix.rows * total);
    for row in 0..matrix.rows {
        entries.extend((0..n).map(|column| matrix.entry(row, column)));
        entries.extend((0..width).map(|column| right.entry(row, column)));
    }
    let joined = Dense {
        rows: matrix.rows,
        columns: total,
        entries,
    };
    let reduced = reduce(ctx, &joined, false)?;
    if reduced.pivots().iter().any(|&pivot| pivot >= n) {
        return Err(Error::new(
            ErrorKind::Undefined { condition: None },
            if reduced.guards().is_empty() {
                "the system has no solution: its equations are inconsistent"
            } else {
                "the system has no solution for generic values of its parameters; substitute values for them to solve a special case"
            },
        ));
    }
    let reduced_matrix = reduced_entries(ctx, &reduced)?;
    let at = |row: usize, column: usize| reduced_matrix[row * total + column];
    let pivots = reduced.pivots().to_vec();
    let mut parameters = vec![None; n * width];
    let mut index = 0;
    for free in 0..n {
        if pivots.contains(&free) {
            continue;
        }
        for column in 0..width {
            let parameter = ctx.fresh_symbol(index, Default::default())?;
            parameters[free * width + column] = Some(parameter);
            index += 1;
        }
    }
    let mut solution = vec![integer(ctx, 0)?; n * width];
    for (slot, parameter) in parameters.iter().enumerate() {
        if let Some(parameter) = parameter {
            solution[slot] = *parameter;
        }
    }
    for (row, &pivot) in pivots.iter().enumerate() {
        for column in 0..width {
            let mut value = at(row, n + column);
            for free in 0..n {
                if let Some(parameter) = parameters[free * width + column] {
                    let coefficient = at(row, free);
                    if !is_zero(ctx, coefficient)? {
                        value = subtract(ctx, value, ctx.multiply(coefficient, parameter)?)?;
                    }
                }
            }
            solution[pivot * width + column] = value;
        }
    }
    Ok((build(ctx, n, width, &solution)?, reduced.guards().to_vec()))
}

fn reduced_entries(ctx: &Ctx<'_>, reduced: &Reduced) -> Result<Vec<Expr>, Error> {
    Ok(match reduced {
        Reduced::Exact(reduction) => {
            let mut entries = Vec::with_capacity(reduction.reduced.entries.len());
            for value in &reduction.reduced.entries {
                entries.push(super::rational_expression(ctx, value)?);
            }
            entries
        }
        Reduced::Symbolic(reduction) => reduction.reduced.clone(),
    })
}
