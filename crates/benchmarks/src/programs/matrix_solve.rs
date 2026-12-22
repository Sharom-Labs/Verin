//! SymPy's benchmark suite, `benchmarks/solve.py` and
//! `slow_benchmarks/solve.py`: the matrix classes. `TimeMatrixOperations`
//! and `TimeMatrixArithmetic` take leading `n × n` blocks of the suite's
//! `10 × 10` integer matrix with the first `k` of its listed positions
//! (those with row and column at most `n`, as the original filters them)
//! replaced by the symbol `x`; `TimeMatrixSolve*` solve the suite's
//! `3 × 3` matrices of symbols `a_ij` (and the symmetric `a_min(i,j)max(i,j)`)
//! against the column of symbols `b_i0`.
//!
//! Matrices are built in setup, as the originals build them in `setup`.

use verin::*;

use super::{integer, symbol, text};
use crate::session::{Program, Session};

const BIG: [[i64; 10]; 10] = [
    [3, 8, 10, 5, 10, 7, 10, 10, 8, 6],
    [10, 9, 3, 7, 10, 1, 4, 2, 8, 1],
    [5, 9, 9, 0, 2, 10, 5, 9, 3, 9],
    [1, 8, 0, 7, 8, 8, 0, 4, 1, 10],
    [6, 5, 3, 0, 3, 4, 6, 1, 10, 5],
    [7, 10, 8, 9, 10, 7, 2, 8, 3, 2],
    [10, 8, 5, 10, 3, 5, 10, 4, 2, 3],
    [8, 4, 10, 9, 1, 9, 7, 4, 8, 6],
    [6, 2, 4, 1, 1, 0, 1, 3, 1, 9],
    [9, 2, 6, 10, 9, 4, 10, 2, 1, 8],
];

/// The suite's symbol positions, in its order (only the leading ones are
/// ever used: at most 5).
const LOCATIONS: [(usize, usize); 30] = [
    (2, 2),
    (1, 9),
    (0, 0),
    (0, 7),
    (9, 1),
    (6, 9),
    (8, 9),
    (4, 0),
    (3, 8),
    (3, 2),
    (2, 8),
    (1, 8),
    (5, 3),
    (5, 9),
    (6, 4),
    (5, 5),
    (7, 9),
    (5, 1),
    (1, 0),
    (3, 3),
    (7, 1),
    (2, 5),
    (1, 5),
    (4, 4),
    (4, 2),
    (7, 3),
    (3, 4),
    (6, 6),
    (9, 5),
    (1, 6),
];

/// `Matrix(n, n, entry)` with `num_symbols` entries replaced by `x`.
fn suite_matrix(ctx: &Ctx<'_>, n: usize, symbols: usize) -> Result<Expr, Error> {
    let x = symbol(ctx, "x")?;
    let chosen: Vec<(usize, usize)> = LOCATIONS
        .iter()
        .copied()
        .filter(|&(i, j)| i <= n && j <= n)
        .take(symbols)
        .collect();
    let mut rows = Vec::with_capacity(n);
    for (i, big_row) in BIG.iter().enumerate().take(n) {
        let mut row = Vec::with_capacity(n);
        for (j, &value) in big_row.iter().enumerate().take(n) {
            row.push(if chosen.contains(&(i, j)) {
                x
            } else {
                integer(ctx, value)?
            });
        }
        rows.push(row);
    }
    ctx.matrix(&rows, MatrixOptions::default())
}

fn rank(session: &Session<'_, '_>, n: usize, symbols: usize) -> Result<String, Error> {
    let ctx = session.ctx();
    let m = suite_matrix(ctx, n, symbols)?;
    let result = session.measure(|| ctx.rank(m, RankOptions::default()))?;
    text(ctx, result)
}

fn row_reduce(session: &Session<'_, '_>, n: usize, symbols: usize) -> Result<String, Error> {
    let ctx = session.ctx();
    let m = suite_matrix(ctx, n, symbols)?;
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

fn determinant(session: &Session<'_, '_>, n: usize, symbols: usize) -> Result<String, Error> {
    let ctx = session.ctx();
    let m = suite_matrix(ctx, n, symbols)?;
    let result =
        session.measure(|| ctx.force(ctx.determinant(m, DeterminantOptions::default())?))?;
    text(ctx, result)
}

fn multiply(session: &Session<'_, '_>, n: usize, symbols: usize) -> Result<String, Error> {
    let ctx = session.ctx();
    let m = suite_matrix(ctx, n, symbols)?;
    let result = session.measure(|| ctx.matrix_multiply(m, m, MatrixMultiplyOptions::default()))?;
    text(ctx, result)
}

fn add(session: &Session<'_, '_>, n: usize, symbols: usize) -> Result<String, Error> {
    let ctx = session.ctx();
    let m = suite_matrix(ctx, n, symbols)?;
    let result = session.measure(|| ctx.matrix_add(m, m, MatrixAddOptions::default()))?;
    text(ctx, result)
}

/// The `3 × 3` matrix of symbols `a{i}{j}` (with `symmetric`, `a{min}{max}`).
fn symbol_matrix(ctx: &Ctx<'_>, symmetric: bool) -> Result<Expr, Error> {
    let mut rows = Vec::with_capacity(3);
    for i in 0..3 {
        let mut row = Vec::with_capacity(3);
        for j in 0..3 {
            let (first, second) = if symmetric && j < i { (j, i) } else { (i, j) };
            row.push(symbol(ctx, &format!("a{first}{second}"))?);
        }
        rows.push(row);
    }
    ctx.matrix(&rows, MatrixOptions::default())
}

fn solve_symbols(session: &Session<'_, '_>, symmetric: bool) -> Result<String, Error> {
    let ctx = session.ctx();
    let a = symbol_matrix(ctx, false)?;
    let b = ctx.matrix(
        &[
            vec![symbol(ctx, "b00")?],
            vec![symbol(ctx, "b10")?],
            vec![symbol(ctx, "b20")?],
        ],
        MatrixOptions::default(),
    )?;
    let m = if symmetric {
        symbol_matrix(ctx, true)?
    } else {
        a
    };
    let result = session.measure(|| ctx.linear_solve(m, b, LinearSolveOptions::default()))?;
    text(ctx, result)
}

pub fn solve(session: &Session<'_, '_>) -> Result<String, Error> {
    solve_symbols(session, false)
}

pub fn solve_symmetric(session: &Session<'_, '_>) -> Result<String, Error> {
    solve_symbols(session, true)
}

macro_rules! sized {
    ($($name:ident => $operation:ident($n:literal, $symbols:literal);)*) => {
        $(
            pub fn $name(session: &Session<'_, '_>) -> Result<String, Error> {
                $operation(session, $n, $symbols)
            }
        )*
    };
}

sized! {
    rank_3_0 => rank(3, 0); rank_3_2 => rank(3, 2); rank_3_5 => rank(3, 5);
    rank_4_0 => rank(4, 0); rank_4_2 => rank(4, 2); rank_4_5 => rank(4, 5);
    rank_6_0 => rank(6, 0); rank_6_2 => rank(6, 2); rank_6_5 => rank(6, 5);
    rank_10_0 => rank(10, 0); rank_10_2 => rank(10, 2); rank_10_5 => rank(10, 5);
    row_reduce_3_0 => row_reduce(3, 0); row_reduce_3_2 => row_reduce(3, 2);
    row_reduce_3_5 => row_reduce(3, 5); row_reduce_4_0 => row_reduce(4, 0);
    row_reduce_4_2 => row_reduce(4, 2); row_reduce_4_5 => row_reduce(4, 5);
    row_reduce_6_0 => row_reduce(6, 0); row_reduce_6_2 => row_reduce(6, 2);
    row_reduce_6_5 => row_reduce(6, 5); row_reduce_10_0 => row_reduce(10, 0);
    row_reduce_10_2 => row_reduce(10, 2); row_reduce_10_5 => row_reduce(10, 5);
    determinant_3_0 => determinant(3, 0); determinant_3_2 => determinant(3, 2);
    determinant_3_5 => determinant(3, 5); determinant_4_0 => determinant(4, 0);
    determinant_4_2 => determinant(4, 2); determinant_4_5 => determinant(4, 5);
    determinant_6_0 => determinant(6, 0); determinant_6_2 => determinant(6, 2);
    determinant_6_5 => determinant(6, 5); determinant_10_0 => determinant(10, 0);
    determinant_10_2 => determinant(10, 2); determinant_10_5 => determinant(10, 5);
    multiply_3_0 => multiply(3, 0); multiply_3_5 => multiply(3, 5);
    multiply_4_0 => multiply(4, 0); multiply_4_5 => multiply(4, 5);
    multiply_6_0 => multiply(6, 0); multiply_6_5 => multiply(6, 5);
    multiply_10_0 => multiply(10, 0); multiply_10_5 => multiply(10, 5);
    add_3_0 => add(3, 0); add_3_5 => add(3, 5);
    add_4_0 => add(4, 0); add_4_5 => add(4, 5);
    add_6_0 => add(6, 0); add_6_5 => add(6, 5);
    add_10_0 => add(10, 0); add_10_5 => add(10, 5);
}

/// The programs by workload id: `TimeMatrixOperations` (`benchmarks/solve.py`
/// with sizes 3 and 4, `slow_benchmarks/solve.py` with 6 and 10; parameter
/// index `3 * size + symbols`), `TimeMatrixArithmetic` (sizes 3, 4, 6, 10
/// times 0 or 5 symbols), and the solves.
pub(crate) fn programs() -> Vec<(String, Program)> {
    const FAST: &str = "sympy-bench:benchmarks.solve:";
    const SLOW: &str = "sympy-bench:slow_benchmarks.solve:";
    type Row = (&'static str, [Program; 12]);
    let operations: [Row; 5] = [
        (
            "time_rank",
            [
                rank_3_0, rank_3_2, rank_3_5, rank_4_0, rank_4_2, rank_4_5, rank_6_0, rank_6_2,
                rank_6_5, rank_10_0, rank_10_2, rank_10_5,
            ],
        ),
        (
            "time_rref",
            [
                row_reduce_3_0,
                row_reduce_3_2,
                row_reduce_3_5,
                row_reduce_4_0,
                row_reduce_4_2,
                row_reduce_4_5,
                row_reduce_6_0,
                row_reduce_6_2,
                row_reduce_6_5,
                row_reduce_10_0,
                row_reduce_10_2,
                row_reduce_10_5,
            ],
        ),
        ("time_det", DETERMINANTS),
        ("time_det_bareiss", DETERMINANTS),
        ("time_det_berkowitz", DETERMINANTS),
    ];
    let mut all = Vec::new();
    for (method, programs) in operations {
        for (index, program) in programs.into_iter().enumerate() {
            let (prefix, parameter) = if index < 6 {
                (FAST, index)
            } else {
                (SLOW, index - 6)
            };
            all.push((
                format!("{prefix}TimeMatrixOperations.{method}[{parameter}]"),
                program,
            ));
        }
    }
    let arithmetic: [(&str, [Program; 8]); 2] = [
        (
            "time_dense_multiply",
            [
                multiply_3_0,
                multiply_3_5,
                multiply_4_0,
                multiply_4_5,
                multiply_6_0,
                multiply_6_5,
                multiply_10_0,
                multiply_10_5,
            ],
        ),
        (
            "time_dense_add",
            [
                add_3_0, add_3_5, add_4_0, add_4_5, add_6_0, add_6_5, add_10_0, add_10_5,
            ],
        ),
    ];
    for (method, programs) in arithmetic {
        for (index, program) in programs.into_iter().enumerate() {
            all.push((
                format!("{FAST}TimeMatrixArithmetic.{method}[{index}]"),
                program,
            ));
        }
    }
    // `params = ['GE', 'LU', 'ADJ']`: one Verin solve for every method.
    for index in 0..3 {
        all.push((
            format!("{FAST}TimeMatrixSolve.time_solve[{index}]"),
            solve as Program,
        ));
        all.push((
            format!("{FAST}TimeMatrixSolve.time_solve_sym[{index}]"),
            solve_symmetric,
        ));
    }
    all.push((format!("{FAST}TimeMatrixSolve2.time_lusolve[0]"), solve));
    all.push((
        format!("{FAST}TimeMatrixSolve2.time_cholesky_solve[0]"),
        solve_symmetric,
    ));
    all.push((
        format!("{FAST}TimeMatrixSolve2.time_LDLsolve[0]"),
        solve_symmetric,
    ));
    all
}

const DETERMINANTS: [Program; 12] = [
    determinant_3_0,
    determinant_3_2,
    determinant_3_5,
    determinant_4_0,
    determinant_4_2,
    determinant_4_5,
    determinant_6_0,
    determinant_6_2,
    determinant_6_5,
    determinant_10_0,
    determinant_10_2,
    determinant_10_5,
];
