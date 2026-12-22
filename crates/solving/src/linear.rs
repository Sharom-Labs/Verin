//! `method="gauss"`: linear systems by Gauss–Jordan elimination of the
//! augmented matrix `[A | b]`: over the rationals here when every
//! coefficient is a number, otherwise through the linear-algebra area's
//! `row_reduce`.
//!
//! A pivot in the right side's column means no solution; unknowns without
//! a pivot are free, and the answer is a family over them. Symbolic pivots
//! are divided by under guards `p ≠ 0`, which become the case split.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView, Value};

use crate::build::{self, builtin_arguments};
use crate::operation::Solver;
use crate::polynomial::Polynomial;
use crate::value::{self, Case};

mod lu;
mod numeric;

/// A row of the augmented matrix: its nonzero entries `(column, value)`
/// in column order, the right side at column `n`.
type Row = Vec<(usize, Expr)>;

/// Reduced rows and the guards of the pivots divided by.
type Reduced = (Vec<Row>, Vec<Expr>);

pub(crate) fn solve(
    solver: &Solver<'_, '_>,
    forms: &[Expr],
    polynomials: &[Polynomial],
    unknowns: &[Expr],
    depth: u32,
) -> Result<Vec<Case>, Error> {
    let ctx = solver.ctx;
    let n = unknowns.len();
    let mut coefficients: Vec<Row> = Vec::with_capacity(polynomials.len());
    let mut symbolic = vec![0usize; n];
    let mut numbers = true;
    for p in polynomials {
        let mut row = Vec::with_capacity(p.terms.len());
        for (exponents, coefficient) in &p.terms {
            let (column, value) = match exponents.iter().position(|&e| e == 1) {
                Some(column) => (column, *coefficient),
                None => (n, build::negate(ctx, *coefficient)?),
            };
            if build::rational_value(ctx, value)?.is_none() {
                numbers = false;
                if column < n {
                    symbolic[column] += 1;
                }
            }
            row.push((column, value));
        }
        coefficients.push(row);
    }
    // Columns whose coefficients are numbers first, so pivots are numbers
    // where possible and no case split is needed for them (`a·x + b = 5`
    // solved for `a, b` gives `b` in terms of a free `a`).
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by_key(|&column| symbolic[column]);
    let mut position = vec![0; n + 1];
    for (index, &column) in order.iter().enumerate() {
        position[column] = index;
    }
    position[n] = n;
    let permuted: Vec<Row> = coefficients
        .into_iter()
        .map(|row| {
            let mut row: Row = row.into_iter().map(|(c, v)| (position[c], v)).collect();
            row.sort_by_key(|&(c, _)| c);
            row
        })
        .collect();
    let ordered: Vec<Expr> = order.iter().map(|&column| unknowns[column]).collect();
    let (entries, guards) = if !solver.allows(crate::operation::Method::Gauss) {
        let Some(reduced) = lu::reduce(ctx, &permuted, n)? else {
            return solver.unsolved(forms, unknowns);
        };
        reduced
    } else if numbers {
        let reduced = numeric::reduce(ctx, rational_rows(ctx, &permuted)?, n + 1)?;
        (reduced, Vec::new())
    } else {
        match reduce_symbolic(ctx, &permuted, n)? {
            Some(reduced) => reduced,
            None => return solver.unsolved(forms, unknowns),
        }
    };
    let mut pivots = Vec::new();
    for row in &entries {
        match row.first() {
            Some(&(column, _)) if column == n => {
                let empty = value::empty_set(ctx)?;
                return crate::cases::split(solver, forms, unknowns, empty, &guards, depth);
            }
            Some(&(column, _)) => pivots.push(column),
            None => {}
        }
    }
    let mut is_pivot = vec![false; n];
    for &pivot in &pivots {
        is_pivot[pivot] = true;
    }
    let zero = build::integer(ctx, 0)?;
    let mut values: Vec<Expr> = unknowns.to_vec();
    for (row, &pivot) in entries.iter().filter(|row| !row.is_empty()).zip(&pivots) {
        let mut terms = Vec::with_capacity(row.len());
        for &(column, entry) in &row[1..] {
            if column == n {
                terms.push(entry);
            } else if !is_pivot[column] {
                let term = ctx.multiply(entry, ordered[column])?;
                terms.push(build::negate(ctx, term)?);
            }
        }
        values[order[pivot]] = if terms.is_empty() {
            zero
        } else {
            build::add(ctx, &terms)?
        };
    }
    let element = value::element(ctx, &values)?;
    let free_unknowns: Vec<Expr> = (0..n)
        .filter(|&c| !is_pivot[position[c]])
        .map(|c| unknowns[c])
        .collect();
    let generic = value::image_set(ctx, element, &free_unknowns)?;
    let cases = crate::cases::split(solver, forms, unknowns, generic, &guards, depth)?;
    crate::domain::restrict(solver, cases, forms, unknowns)
}

/// The augmented rows as numbers.
fn rational_rows(ctx: &Ctx<'_>, rows: &[Row]) -> Result<Vec<numeric::Sparse>, Error> {
    let mut numbers = Vec::with_capacity(rows.len());
    for row in rows {
        let mut values = Vec::with_capacity(row.len());
        for &(column, entry) in row {
            let value = build::rational_value(ctx, entry)?
                .ok_or_else(|| crate::internal("a coefficient is not a number"))?;
            values.push((column, value));
        }
        numbers.push(values);
    }
    Ok(numbers)
}

/// The reduced rows through the linear-algebra area's `row_reduce`, and
/// the guards `p ≠ 0` of the symbolic pivots it divided by. The solver
/// handles their exceptional cases itself, so ask for just the generic branch.
fn reduce_symbolic(ctx: &Ctx<'_>, rows: &[Row], n: usize) -> Result<Option<Reduced>, Error> {
    let zero = build::integer(ctx, 0)?;
    let mut tuples = Vec::with_capacity(rows.len());
    for row in rows {
        let mut dense = vec![zero; n + 1];
        for &(column, entry) in row {
            dense[column] = entry;
        }
        tuples.push(build::tuple(ctx, &dense)?);
    }
    let matrix = build::call(ctx, "matrix", &tuples)?;
    let result = ctx.call_named("row_reduce", &[Value::Expr(matrix)])?;
    let generic = build::operation(ctx, "matrix_generic", &[result])?;
    let reduced = build::operation(ctx, "row_reduction.matrix", &[Value::Expr(generic)])?;
    let (reduced, guards) = match ctx.view(reduced)? {
        NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
        _ => (reduced, Vec::new()),
    };
    let NodeView::Call {
        arguments: reduced_rows,
        ..
    } = ctx.view(reduced)?
    else {
        return Ok(None);
    };
    let mut entries = Vec::with_capacity(reduced_rows.len());
    for &row in reduced_rows {
        match builtin_arguments(ctx, row, BuiltinFunction::Tuple)? {
            Some(items) if items.len() == n + 1 => {
                let mut sparse = Vec::new();
                for (column, &entry) in items.iter().enumerate() {
                    if !build::is_zero(ctx, entry)? {
                        sparse.push((column, entry));
                    }
                }
                entries.push(sparse);
            }
            _ => return Ok(None),
        }
    }
    Ok(Some((entries, guards)))
}
