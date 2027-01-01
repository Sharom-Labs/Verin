//! Linear systems `y' = A(x) y + g(x)` whose matrix has rational entries:
//! the solutions `exp(∫ w) P` of [`crate::rational_system`] as expressions.

use verin_kernel::{Error, Expr};

use crate::build;
use crate::field::{Field, FunctionField, ParameterField};
use crate::linear::variation;
use crate::linear_algebra;
use crate::problem::{Outcome, Solver};
use crate::rational_system::{
    HyperexponentialSpace, RationalMatrix, hyperexponential_solutions, rational_solutions,
};
use crate::reading::{self, Constant, Reader};
use crate::system::{Families, LinearSystem, SystemFamily, verify, without_guards};

type Entries = Vec<Expr>;

/// The family of the hyperexponential solutions, general when there are as
/// many as unknowns, once for each case of the parameters in the integrals.
/// Every one of them passes [`verify`].
pub fn solve(solver: &Solver<'_, '_>, system: &LinearSystem) -> Result<Families, Error> {
    without_guards(solver, system, solve_plain)
}

fn solve_plain(solver: &Solver<'_, '_>, system: &LinearSystem) -> Result<Families, Error> {
    let ctx = solver.ctx;
    let n = system.matrix.len();
    if n == 0 || system.right.len() != n || system.matrix.iter().any(|row| row.len() != n) {
        return Err(crate::internal("the matrix of a system is not square"));
    }
    let entries: Entries = system.matrix.iter().flatten().copied().collect();
    let Some(parameters) = reading::parameters(ctx, system.x, &entries)? else {
        return Ok(Err(Outcome::NotApplicable));
    };
    let k = ParameterField::new(ctx, parameters.expressions.len());
    k.recording.set(true);
    let f = FunctionField::new(&k);
    let reader = Reader::new(&f, system.x, &parameters)?;
    let real = system.real && reader.real;
    let matrix: RationalMatrix<Constant> = system
        .matrix
        .iter()
        .map(|row| row.iter().map(|entry| reader.read(*entry)).collect())
        .collect::<Result<_, _>>()?;
    let found = hyperexponential_solutions(&f, &matrix)?;
    let mut columns: Vec<Entries> = Vec::with_capacity(found.dimension());
    for space in &found.spaces {
        let scale = reader.exponential_of_integral(
            solver.services,
            &space.logarithmic_derivative,
            &k.one(),
        )?;
        for vector in &space.vectors {
            let mut column = Vec::with_capacity(n);
            for p in vector {
                column.push(build::multiply(ctx, &[reader.polynomial(p)?, scale])?);
            }
            columns.push(column);
        }
    }
    let is_whole = columns.len() == n;
    if is_whole {
        record_independence(&f, &found.spaces)?;
    }
    let mut homogeneous = true;
    for right in &system.right {
        homogeneous = homogeneous && solver.is_zero(*right)?;
    }
    let particular = if homogeneous {
        vec![Particular::default()]
    } else {
        let found = particular(solver, system, &columns, is_whole)?;
        if found.is_empty() {
            return Ok(Err(Outcome::NotFound(
                "no solution with the right side was found",
            )));
        }
        found
    };
    if columns.is_empty() && homogeneous {
        return Ok(Err(
            if found.complete_over_extensions && parameters.expressions.is_empty() {
                Outcome::NoneExists("no solution but zero is hyperexponential")
            } else {
                Outcome::NotFound("no hyperexponential solution was found")
            },
        ));
    }
    let constants = solver.symbols(columns.len(), real)?;
    let mut families = Vec::new();
    for part in &particular {
        let mut values = Vec::with_capacity(n);
        for row in 0..n {
            let mut terms = Vec::with_capacity(columns.len() + 1);
            for (constant, column) in constants.iter().zip(&columns) {
                terms.push(build::multiply(ctx, &[*constant, column[row]])?);
            }
            terms.extend(part.values.get(row));
            values.push(build::add(ctx, &terms)?);
        }
        let mut family = SystemFamily {
            values,
            constants: constants.clone(),
            conditions: part.conditions.clone(),
            nonzero: reader.recorded()?,
            is_general: is_whole,
        };
        if !verify(solver, system, &mut family)? {
            return Ok(Err(Outcome::NotProved));
        }
        families.push(family);
    }
    Ok(Ok(families))
}

/// A solution with the right side where the conditions hold.
#[derive(Default)]
struct Particular {
    values: Entries,
    conditions: Vec<Expr>,
}

/// Records where a whole basis stays one for special values of the
/// parameters.
///
/// The determinant of the vectors `P` is `c exp(∫ tr A - Σ w)` by Liouville's
/// formula, a product of powers of monic polynomials in `x` times its
/// leading coefficient `c`. So the solutions are dependent exactly where `c`
/// vanishes, as the two for the rates `a` and `b` can be for `a = b`. The
/// divisions of the elimination are no conditions of the answer.
fn record_independence(
    f: &FunctionField<'_, ParameterField<'_, '_>>,
    spaces: &[HyperexponentialSpace<Constant>],
) -> Result<(), Error> {
    let k = f.constants;
    let rows: RationalMatrix<Constant> = spaces
        .iter()
        .flat_map(|space| &space.vectors)
        .map(|vector| vector.iter().map(|p| f.polynomial(p)).collect())
        .collect();
    let recording = k.recording.replace(false);
    let determinant = linear_algebra::determinant(f, rows);
    k.recording.set(recording);
    let determinant = determinant?;
    if f.is_zero(&determinant) {
        return Err(crate::internal("the solutions of a system are dependent"));
    }
    k.record(&determinant.numerator.leading_coefficient(k).numerator);
    Ok(())
}

/// A rational solution with the right side, or one by variation of
/// parameters from a whole basis, in each case of the integrals. Nothing
/// when none was found.
fn particular(
    solver: &Solver<'_, '_>,
    system: &LinearSystem,
    columns: &[Entries],
    is_whole: bool,
) -> Result<Vec<Particular>, Error> {
    let ctx = solver.ctx;
    let n = system.matrix.len();
    let mut all: Entries = system.matrix.iter().flatten().copied().collect();
    all.extend_from_slice(&system.right);
    if let Some(parameters) = reading::parameters(ctx, system.x, &all)? {
        let k = ParameterField::new(ctx, parameters.expressions.len());
        let f = FunctionField::new(&k);
        let reader = Reader::new(&f, system.x, &parameters)?;
        let matrix: RationalMatrix<Constant> = system
            .matrix
            .iter()
            .map(|row| row.iter().map(|entry| reader.read(*entry)).collect())
            .collect::<Result<_, _>>()?;
        let right = system
            .right
            .iter()
            .map(|entry| reader.read(*entry))
            .collect::<Result<Vec<_>, _>>()?;
        for (values, multiples) in rational_solutions(&f, &matrix, &[right])?.0 {
            let Some(multiple) = multiples.first().filter(|c| !k.is_zero(c)) else {
                continue;
            };
            let inverse = k.inverse(multiple)?;
            return values
                .iter()
                .map(|value| reader.fraction(&f.scale(value, &inverse)?))
                .collect::<Result<Entries, _>>()
                .map(|values| {
                    vec![Particular {
                        values,
                        conditions: Vec::new(),
                    }]
                });
        }
    }
    if !is_whole {
        return Ok(Vec::new());
    }
    let rows: Vec<Entries> = (0..n)
        .map(|row| columns.iter().map(|column| column[row]).collect())
        .collect();
    let Some(integrals) = variation::integrals(solver, system.x, &rows, &system.right)? else {
        return Ok(Vec::new());
    };
    let mut found = Vec::new();
    for case in variation::cases(solver, system.x, &integrals)? {
        let mut values = Vec::with_capacity(n);
        for row in &rows {
            let terms = row
                .iter()
                .zip(&case.integrals)
                .map(|(entry, integral)| build::multiply(ctx, &[*integral, *entry]))
                .collect::<Result<Vec<_>, _>>()?;
            values.push(build::add(ctx, &terms)?);
        }
        found.push(Particular {
            values,
            conditions: case.conditions,
        });
    }
    Ok(found)
}
