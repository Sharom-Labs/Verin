//! `method="gauss"`: linear systems by Gauss–Jordan elimination of the
//! augmented matrix `[A | b]` (the linear-algebra area's `row_reduce`).
//!
//! A pivot in the right side's column means no solution; unknowns without
//! a pivot are free, and the answer is a family over them. Symbolic pivots
//! are divided by under guards `p ≠ 0`, which become the case split.

use cedar_kernel::{BuiltinFunction, Error, Expr, NodeView, Value};

use crate::build::{self, builtin_arguments};
use crate::operation::Solver;
use crate::polynomial::Polynomial;
use crate::value::{self, Case};

pub(crate) fn solve(
    solver: &Solver<'_, '_>,
    forms: &[Expr],
    polynomials: &[Polynomial],
    unknowns: &[Expr],
    depth: u32,
) -> Result<Vec<Case>, Error> {
    let ctx = solver.ctx;
    let n = unknowns.len();
    let mut coefficients = Vec::with_capacity(polynomials.len());
    for p in polynomials {
        let mut row = Vec::with_capacity(n + 1);
        let mut exponents = vec![0u32; n];
        for index in 0..n {
            exponents[index] = 1;
            row.push(p.coefficient(ctx, &exponents)?);
            exponents[index] = 0;
        }
        row.push(build::negate(ctx, p.coefficient(ctx, &exponents)?)?);
        coefficients.push(row);
    }
    // Columns whose coefficients are numbers first, so pivots are numbers
    // where possible and no case split is needed for them (`a·x + b = 5`
    // solved for `a, b` gives `b` in terms of a free `a`).
    let mut symbolic = vec![0usize; n];
    for row in &coefficients {
        for (column, &entry) in row[..n].iter().enumerate() {
            if build::rational_value(ctx, entry)?.is_none() {
                symbolic[column] += 1;
            }
        }
    }
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by_key(|&column| symbolic[column]);
    let mut rows = Vec::with_capacity(coefficients.len());
    for row in &coefficients {
        let mut permuted: Vec<Expr> = order.iter().map(|&column| row[column]).collect();
        permuted.push(row[n]);
        rows.push(build::tuple(ctx, &permuted)?);
    }
    let ordered: Vec<Expr> = order.iter().map(|&column| unknowns[column]).collect();
    let matrix = build::call(ctx, "matrix", &rows)?;
    let reduced = build::operation(ctx, "row_reduce", &[Value::Expr(matrix)])?;
    let (reduced, guards) = match ctx.view(reduced)? {
        NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
        _ => (reduced, Vec::new()),
    };
    let NodeView::Call {
        arguments: reduced_rows,
        ..
    } = ctx.view(reduced)?
    else {
        return solver.unsolved(forms, unknowns);
    };
    let mut entries: Vec<&[Expr]> = Vec::with_capacity(reduced_rows.len());
    for &row in reduced_rows {
        match builtin_arguments(ctx, row, BuiltinFunction::Tuple)? {
            Some(items) if items.len() == n + 1 => entries.push(items),
            _ => return solver.unsolved(forms, unknowns),
        }
    }
    let mut pivots = Vec::new();
    for row in &entries {
        let mut pivot = None;
        for (column, &entry) in row.iter().enumerate() {
            if !build::is_zero(ctx, entry)? {
                pivot = Some(column);
                break;
            }
        }
        match pivot {
            Some(column) if column == n => {
                let empty = value::empty_set(ctx)?;
                return crate::cases::split(solver, forms, unknowns, empty, &guards, depth);
            }
            Some(column) => pivots.push(column),
            None => {}
        }
    }
    let free: Vec<usize> = (0..n).filter(|c| !pivots.contains(c)).collect();
    let mut values: Vec<Expr> = unknowns.to_vec();
    for (row, &pivot) in entries.iter().zip(&pivots) {
        let mut terms = vec![row[n]];
        for &column in &free {
            if !build::is_zero(ctx, row[column])? {
                let term = ctx.multiply(row[column], ordered[column])?;
                terms.push(build::negate(ctx, term)?);
            }
        }
        values[order[pivot]] = build::add(ctx, &terms)?;
    }
    let element = value::element(ctx, &values)?;
    let mut free_unknowns: Vec<Expr> = free.iter().map(|&c| ordered[c]).collect();
    free_unknowns.sort_by_key(|u| unknowns.iter().position(|v| v == u));
    let generic = value::image_set(ctx, element, &free_unknowns)?;
    let cases = crate::cases::split(solver, forms, unknowns, generic, &guards, depth)?;
    crate::domain::restrict(solver, cases, forms, unknowns)
}
