//! SymPy's benchmark suite: `slow_benchmarks/matrices.py`, the operations
//! Verin's linear algebra runs (determinants, characteristic polynomials,
//! row reduction, rank, null spaces, inverses, and linear solves) on the
//! suite's matrices at their sizes: `A`, `B`, `C`, `D` are the leading
//! `6 × 6` blocks of the suite's `8 × 8` matrices, `AD` to `DD` its `4 × 4`
//! diagonalizable matrices, and `O4` the column of four ones.
//!
//! The matrices are built in setup, as the original builds them at import
//! time; only the operation is measured.

use verin::*;

use super::{integer, symbol, text};
use crate::session::Session;

/// The suite's `C` (its leading 6 × 6 block), row by row.
const C: [[&str; 6]; 6] = [
    [
        "-3/4",
        "45/32 - 37*I/16",
        "1/4 + I/2",
        "-129/64 - 9*I/64",
        "1/4 - 5*I/16",
        "65/128 + 87*I/64",
    ],
    [
        "-149/64 + 49*I/32",
        "-177/128 - 1369*I/128",
        "125/64 + 87*I/64",
        "-2063/256 + 541*I/128",
        "85/256 - 33*I/16",
        "805/128 + 2415*I/512",
    ],
    [
        "1/2 - I",
        "9/4 + 55*I/16",
        "-3/4",
        "45/32 - 37*I/16",
        "1/4 + I/2",
        "-129/64 - 9*I/64",
    ],
    [
        "-5/8 - 39*I/16",
        "2473/256 + 137*I/64",
        "-149/64 + 49*I/32",
        "-177/128 - 1369*I/128",
        "125/64 + 87*I/64",
        "-2063/256 + 541*I/128",
    ],
    [
        "1 + I",
        "-19/4 + 5*I/4",
        "1/2 - I",
        "9/4 + 55*I/16",
        "-3/4",
        "45/32 - 37*I/16",
    ],
    [
        "21/8 + I",
        "-537/64 + 143*I/16",
        "-5/8 - 39*I/16",
        "2473/256 + 137*I/64",
        "-149/64 + 49*I/32",
        "-177/128 - 1369*I/128",
    ],
];

/// The suite's `D` (its leading 6 × 6 block), row by row.
const D: [[&str; 6]; 6] = [
    [
        "-3/4",
        "45/32 - 37*I/16",
        "1/4 + x/2",
        "-129/64 - 9*y/64",
        "1/4 - 5*z/16",
        "65/128 + 87*I/64",
    ],
    [
        "-149/64 + 49*z/32",
        "-177/128 - 1369*I/128",
        "125/64 + 87*x/64",
        "-2063/256 + 541*y/128",
        "85/256 - 33*z/16",
        "805/128 + 2415*I/512",
    ],
    [
        "1/2 - z",
        "9/4 + 55*I/16",
        "-3/4",
        "45/32 - 37*x/16",
        "1/4 + y/2",
        "-129/64 - 9*z/64",
    ],
    [
        "-5/8 - 39*y/16",
        "2473/256 + 137*z/64",
        "-149/64 + 49*I/32",
        "-177/128 - 1369*x/128",
        "125/64 + 87*y/64",
        "-2063/256 + 541*z/128",
    ],
    [
        "1 + y",
        "-19/4 + 5*z/4",
        "1/2 - I",
        "9/4 + 55*x/16",
        "-3/4",
        "45/32 - 37*y/16",
    ],
    [
        "21/8 + x",
        "-537/64 + 143*y/16",
        "-5/8 - 39*z/16",
        "2473/256 + 137*I/64",
        "-149/64 + 49*x/32",
        "-177/128 - 1369*y/128",
    ],
];

const AD: [[&str; 4]; 4] = [
    ["x + 1", "1 - x", "0", "0"],
    ["1 - x", "x + 1", "0", "x + 1"],
    ["0", "1 - x", "x + 1", "0"],
    ["0", "0", "0", "x + 1"],
];

const BD: [[&str; 4]; 4] = [
    ["x", "x + 1", "0", "0"],
    ["x + 8", "x + 9", "0", "x + 11"],
    ["0", "x + 17", "x + 18", "0"],
    ["0", "0", "0", "x + 27"],
];

const CD: [[&str; 4]; 4] = [
    ["-3/4", "45/32 - 37*I/16", "0", "0"],
    [
        "-149/64 + 49*I/32",
        "-177/128 - 1369*I/128",
        "0",
        "-2063/256 + 541*I/128",
    ],
    ["0", "9/4 + 55*I/16", "2473/256 + 137*I/64", "0"],
    ["0", "0", "0", "-177/128 - 1369*I/128"],
];

const DD: [[&str; 4]; 4] = [
    ["-3/4", "45/32 - 37*I/16", "0", "0"],
    [
        "-149/64 + 49*z/32",
        "-177/128 - 1369*I/128",
        "0",
        "541*y/128 - 2063/256",
    ],
    ["0", "9/4 + 55*I/16", "137*z/64 + 2473/256", "0"],
    ["0", "0", "0", "-1369*x/128 - 177/128"],
];

pub(crate) fn parsed(ctx: &Ctx<'_>, rows: &[&[&str]]) -> Result<Expr, Error> {
    let mut built = Vec::with_capacity(rows.len());
    for row in rows {
        let mut entries = Vec::with_capacity(row.len());
        for entry in row.iter() {
            entries.push(ctx.parse(entry, ParseOptions::default())?);
        }
        built.push(entries);
    }
    ctx.matrix(&built, MatrixOptions::default())
}

/// `Matrix(8, 8, ([1+x, 1-x]*4 + [1-x, 1+x]*4)*4)[:6, :6]`: `1 + x` where
/// the row and column have equal parity, `1 - x` elsewhere.
fn matrix_a(ctx: &Ctx<'_>) -> Result<Expr, Error> {
    let x = symbol(ctx, "x")?;
    let one = integer(ctx, 1)?;
    let plus = ctx.add(one, x)?;
    let minus = ctx.add(one, ctx.multiply(integer(ctx, -1)?, x)?)?;
    let rows: Vec<Vec<Expr>> = (0..6)
        .map(|i| {
            (0..6)
                .map(|j| if (i + j) % 2 == 0 { plus } else { minus })
                .collect()
        })
        .collect();
    ctx.matrix(&rows, MatrixOptions::default())
}

/// `Matrix(8, 8, [x + i for i in range(64)])[:6, :6]`.
fn matrix_b(ctx: &Ctx<'_>) -> Result<Expr, Error> {
    let x = symbol(ctx, "x")?;
    let mut rows = Vec::with_capacity(6);
    for i in 0..6 {
        let mut row = Vec::with_capacity(6);
        for j in 0..6 {
            row.push(ctx.add(x, integer(ctx, 8 * i + j)?)?);
        }
        rows.push(row);
    }
    ctx.matrix(&rows, MatrixOptions::default())
}

pub(crate) fn rows_of<'t, const N: usize>(
    table: &'t [[&'static str; N]],
) -> Vec<&'t [&'static str]> {
    table.iter().map(|row| row.as_slice()).collect()
}

/// One of the suite's 6 × 6 matrices, by letter.
pub(crate) fn six(ctx: &Ctx<'_>, letter: char) -> Result<Expr, Error> {
    // Symbols first, so parsing finds them.
    for name in ["x", "y", "z"] {
        symbol(ctx, name)?;
    }
    match letter {
        'A' => matrix_a(ctx),
        'B' => matrix_b(ctx),
        'C' => parsed(ctx, &rows_of(&C)),
        _ => parsed(ctx, &rows_of(&D)),
    }
}

/// One of the suite's 4 × 4 diagonalizable matrices, by letter.
fn four(ctx: &Ctx<'_>, letter: char) -> Result<Expr, Error> {
    for name in ["x", "y", "z"] {
        symbol(ctx, name)?;
    }
    let table = match letter {
        'A' => &AD,
        'B' => &BD,
        'C' => &CD,
        _ => &DD,
    };
    parsed(ctx, &rows_of(table))
}

fn texts(ctx: &Ctx<'_>, items: &[Expr]) -> Result<String, Error> {
    let mut parts = Vec::with_capacity(items.len());
    for &item in items {
        parts.push(text(ctx, item)?);
    }
    Ok(parts.join("; "))
}

fn determinant(session: &Session<'_, '_>, letter: char) -> Result<String, Error> {
    let ctx = session.ctx();
    let m = six(ctx, letter)?;
    let result =
        session.measure(|| ctx.force(ctx.determinant(m, DeterminantOptions::default())?))?;
    text(ctx, result)
}

fn characteristic_polynomial(session: &Session<'_, '_>, letter: char) -> Result<String, Error> {
    let ctx = session.ctx();
    let m = six(ctx, letter)?;
    let lambda = symbol(ctx, "lambda")?;
    let result = session.measure(|| {
        ctx.characteristic_polynomial(m, lambda, CharacteristicPolynomialOptions::default())
    })?;
    text(ctx, result)
}

fn row_reduce(session: &Session<'_, '_>, letter: char) -> Result<String, Error> {
    let ctx = session.ctx();
    let m = six(ctx, letter)?;
    let (reduced, pivots) = session.measure(|| -> Result<_, Error> {
        let reduced = ctx.row_reduce(m, RowReduceOptions::default())?;
        let reduced = ctx.matrix_generic(reduced, Default::default())?;
        let pivots = ctx.row_reduction_pivot_columns(reduced, Default::default())?;
        let reduced = ctx.row_reduction_matrix(reduced, Default::default())?;
        Ok((reduced, pivots))
    })?;
    let pivots: Vec<String> = pivots.iter().map(Integer::to_decimal).collect();
    Ok(format!(
        "{}; pivots {}",
        text(ctx, reduced)?,
        pivots.join(", ")
    ))
}

fn rank(session: &Session<'_, '_>, letter: char) -> Result<String, Error> {
    let ctx = session.ctx();
    let m = six(ctx, letter)?;
    let result = session.measure(|| ctx.rank(m, RankOptions::default()))?;
    text(ctx, result)
}

fn null_space(session: &Session<'_, '_>, letter: char) -> Result<String, Error> {
    let ctx = session.ctx();
    let m = six(ctx, letter)?;
    let result = session.measure(|| {
        let space = ctx.null_space(m, NullSpaceOptions::default())?;
        ctx.basis(space, Default::default())
    })?;
    texts(ctx, &result)
}

fn inverse(session: &Session<'_, '_>, letter: char) -> Result<String, Error> {
    let ctx = session.ctx();
    let m = four(ctx, letter)?;
    let result = session.measure(|| ctx.force(ctx.inverse(m, InverseOptions::default())?))?;
    text(ctx, result)
}

fn solve(session: &Session<'_, '_>, letter: char) -> Result<String, Error> {
    let ctx = session.ctx();
    let m = four(ctx, letter)?;
    let one = integer(ctx, 1)?;
    let ones = ctx.matrix(
        &[vec![one], vec![one], vec![one], vec![one]],
        MatrixOptions::default(),
    )?;
    let result = session.measure(|| ctx.linear_solve(m, ones, LinearSolveOptions::default()))?;
    text(ctx, result)
}

macro_rules! by_letter {
    ($($name:ident => $operation:ident($letter:literal);)*) => {
        $(
            pub fn $name(session: &Session<'_, '_>) -> Result<String, Error> {
                $operation(session, $letter)
            }
        )*
    };
}

by_letter! {
    determinant_a => determinant('A');
    determinant_b => determinant('B');
    determinant_c => determinant('C');
    determinant_d => determinant('D');
    characteristic_polynomial_a => characteristic_polynomial('A');
    characteristic_polynomial_b => characteristic_polynomial('B');
    characteristic_polynomial_c => characteristic_polynomial('C');
    characteristic_polynomial_d => characteristic_polynomial('D');
    row_reduce_a => row_reduce('A');
    row_reduce_b => row_reduce('B');
    row_reduce_c => row_reduce('C');
    row_reduce_d => row_reduce('D');
    rank_a => rank('A');
    rank_b => rank('B');
    rank_c => rank('C');
    rank_d => rank('D');
    null_space_a => null_space('A');
    null_space_b => null_space('B');
    null_space_c => null_space('C');
    null_space_d => null_space('D');
    inverse_a => inverse('A');
    inverse_b => inverse('B');
    inverse_c => inverse('C');
    inverse_d => inverse('D');
    solve_a => solve('A');
    solve_b => solve('B');
    solve_c => solve('C');
    solve_d => solve('D');
}

/// `slow_benchmarks/matrices.py`: each class's `time_A` to `time_D`.
pub(crate) fn programs() -> Vec<(String, crate::session::Program)> {
    const MATRICES: &str = "sympy-bench:slow_benchmarks.matrices:";
    let classes: [(&str, [crate::session::Program; 4]); 16] = [
        (
            "TimeDetBerkowitz",
            [determinant_a, determinant_b, determinant_c, determinant_d],
        ),
        (
            "TimeDetBareiss",
            [determinant_a, determinant_b, determinant_c, determinant_d],
        ),
        (
            "TimeDetLU",
            [determinant_a, determinant_b, determinant_c, determinant_d],
        ),
        (
            "TimeCharPoly",
            [
                characteristic_polynomial_a,
                characteristic_polynomial_b,
                characteristic_polynomial_c,
                characteristic_polynomial_d,
            ],
        ),
        (
            "TimeRREF",
            [row_reduce_a, row_reduce_b, row_reduce_c, row_reduce_d],
        ),
        ("TimeRank", [rank_a, rank_b, rank_c, rank_d]),
        (
            "TimeNullSpace",
            [null_space_a, null_space_b, null_space_c, null_space_d],
        ),
        ("TimeInvGE", [inverse_a, inverse_b, inverse_c, inverse_d]),
        ("TimeInvLU", [inverse_a, inverse_b, inverse_c, inverse_d]),
        ("TimeGaussJordanSolve", [solve_a, solve_b, solve_c, solve_d]),
        ("TimeLUsolve", [solve_a, solve_b, solve_c, solve_d]),
        ("TimeInvADJ", [inverse_a, inverse_b, inverse_c, inverse_d]),
        ("TimeInvCH", [inverse_a, inverse_b, inverse_c, inverse_d]),
        ("TimeInvLDL", [inverse_a, inverse_b, inverse_c, inverse_d]),
        ("TimeCholeskySolve", [solve_a, solve_b, solve_c, solve_d]),
        ("TimeLDLsolve", [solve_a, solve_b, solve_c, solve_d]),
    ];
    let mut all = Vec::new();
    for (class, programs) in classes {
        for (letter, program) in ["A", "B", "C", "D"].iter().zip(programs) {
            all.push((format!("{MATRICES}{class}.time_{letter}[0]"), program));
        }
    }
    all
}
