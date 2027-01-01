//! Variation of parameters: a solution with a right side from a basis of
//! the solutions without.

use verin_kernel::{Error, Expr};

use crate::build;
use crate::pieces;
use crate::problem::{Equation, Solver};

/// The largest matrix: the determinants are expanded by minors, whose
/// number grows as the factorial.
const SIZE: usize = 6;

/// The determinant of a square matrix of expressions, by minors.
pub fn determinant(solver: &Solver<'_, '_>, matrix: &[Vec<Expr>]) -> Result<Expr, Error> {
    let ctx = solver.ctx;
    ctx.check()?;
    let Some((first, rest)) = matrix.split_first() else {
        return build::integer(ctx, 1);
    };
    let mut terms = Vec::new();
    for (column, entry) in first.iter().enumerate() {
        if build::is_zero(ctx, *entry)? {
            continue;
        }
        let minor: Vec<Vec<Expr>> = rest
            .iter()
            .map(|row| {
                row.iter()
                    .enumerate()
                    .filter(|(other, _)| *other != column)
                    .map(|(_, e)| *e)
                    .collect()
            })
            .collect();
        let sign = build::integer(ctx, if column % 2 == 0 { 1 } else { -1 })?;
        let minor = determinant(solver, &minor)?;
        terms.push(build::multiply(ctx, &[sign, *entry, minor])?);
    }
    build::add(ctx, &terms)
}

/// `Σ yᵢ ∫ uᵢ` where the columns `yᵢ` of `matrix` satisfy
/// `Σ uᵢ columnᵢ = right`: for each `i`, the integral `∫ uᵢ`.
///
/// Returns `None` when the columns are dependent, or too many.
pub fn integrals(
    solver: &Solver<'_, '_>,
    x: Expr,
    matrix: &[Vec<Expr>],
    right: &[Expr],
) -> Result<Option<Vec<Expr>>, Error> {
    let ctx = solver.ctx;
    if matrix.len() > SIZE {
        return Ok(None);
    }
    let plain = |e: Expr| -> Result<Expr, Error> {
        let mut guards = Vec::new();
        build::unguard(ctx, solver.services.simplify(ctx, e)?, &mut guards)
    };
    let wronskian = plain(determinant(solver, matrix)?)?;
    if solver.is_zero(wronskian)? {
        return Ok(None);
    }
    let mut found = Vec::with_capacity(matrix.len());
    for column in 0..matrix.len() {
        let mut replaced = matrix.to_vec();
        for (row, value) in replaced.iter_mut().zip(right) {
            row[column] = *value;
        }
        let above = determinant(solver, &replaced)?;
        let rate = plain(build::divide(ctx, above, wronskian)?)?;
        let integral = solver.services.integrate(ctx, rate, x)?;
        let mut guards = Vec::new();
        found.push(build::unguard(ctx, integral, &mut guards)?);
    }
    Ok(Some(found))
}

/// Values of the integrals for some values of the parameters.
pub struct IntegralCase {
    pub integrals: Vec<Expr>,
    pub conditions: Vec<Expr>,
}

/// The `integrals` once for every case of the parameters that they have.
pub fn cases(
    solver: &Solver<'_, '_>,
    x: Expr,
    integrals: &[Expr],
) -> Result<Vec<IntegralCase>, Error> {
    let ctx = solver.ctx;
    // One expression for all of them: Σ mᵢ Iᵢ.
    let marks = solver.symbols(integrals.len(), false)?;
    let mut terms = Vec::with_capacity(marks.len());
    for (mark, integral) in marks.iter().zip(integrals) {
        terms.push(build::multiply(ctx, &[*mark, *integral])?);
    }
    let whole = build::add(ctx, &terms)?;
    let unknown = solver.symbol(false)?;
    let equation = Equation::new(ctx, x, &[unknown], whole)?;
    let (zero, one) = (build::integer(ctx, 0)?, build::integer(ctx, 1)?);
    let mut found = Vec::new();
    for case in pieces::cases(solver, &equation, whole)? {
        let mut own = Vec::with_capacity(marks.len());
        for index in 0..marks.len() {
            let values: Vec<(Expr, Expr)> = marks
                .iter()
                .enumerate()
                .map(|(other, mark)| (*mark, if other == index { one } else { zero }))
                .collect();
            let Some(value) = build::substitute(ctx, case.value, &values)? else {
                return Err(crate::internal("a mark is not a factor of its integral"));
            };
            own.push(value);
        }
        found.push(IntegralCase {
            integrals: own,
            conditions: case.conditions,
        });
    }
    Ok(found)
}

/// A solution of `lead · y⁽ⁿ⁾ + … = right` for a basis of `n` solutions.
pub fn particular(
    solver: &Solver<'_, '_>,
    x: Expr,
    functions: &[Expr],
    lead: Expr,
    right: Expr,
) -> Result<Option<Expr>, Error> {
    let ctx = solver.ctx;
    let order = functions.len();
    let mut guards = Vec::new();
    let mut matrix = vec![functions.to_vec()];
    for row in 1..order {
        let mut next = Vec::with_capacity(order);
        for function in &matrix[row - 1] {
            let slope = build::derivative(ctx, *function, x)?;
            next.push(build::unguard(ctx, slope, &mut guards)?);
        }
        matrix.push(next);
    }
    let mut column = vec![build::integer(ctx, 0)?; order];
    column[order - 1] = build::divide(ctx, right, lead)?;
    let Some(integrals) = integrals(solver, x, &matrix, &column)? else {
        return Ok(None);
    };
    let mut terms = Vec::with_capacity(order);
    for (function, integral) in functions.iter().zip(integrals) {
        terms.push(build::multiply(ctx, &[*function, integral])?);
    }
    build::add(ctx, &terms).map(Some)
}
