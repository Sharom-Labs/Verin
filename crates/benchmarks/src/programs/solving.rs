//! SymPy's benchmark suite, `benchmarks/solve.py`: the `solve` classes.
//! `TimeSolve01` fits a cubic `c₀ + c₁x + c₂x² + c₃x³` (real symbols)
//! between two points with known values and slopes; `TimeRationalSystem`
//! solves the leading `n × n` block of the suite's integer matrix against
//! its next column, `TimeRationalSystemSymbol` the same equations each
//! times a symbol `y`; `TimeSparseSystem` solves `xᵢ + yᵢ = 0`,
//! `xᵢ − yᵢ + 1 = 0`; `TimeSolveSparsePolySystem` solves `xᵢ² + yᵢ² = 1`,
//! `xᵢ + yᵢ = 2`. `solve` and `linsolve` both become `solve` (the latter
//! with `method="gauss"`). Equations are built in setup, as the originals
//! build them in `setup`.

use cedar::*;

use super::{integer, symbol, text};
use crate::session::{Program, Session};

const M: [[i64; 21]; 20] = [
    [
        43, 5, 36, 0, 92, 47, 98, 62, 30, 12, 14, 91, 64, 71, 39, 95, 7, 8, 11, 0, 74,
    ],
    [
        4, 94, 75, 67, 46, 28, 49, 54, 28, 15, 61, 23, 45, 24, 63, 50, 12, 59, 9, 25, 6,
    ],
    [
        52, 70, 97, 65, 8, 38, 20, 36, 57, 48, 47, 79, 3, 94, 90, 60, 74, 53, 60, 84, 79,
    ],
    [
        0, 82, 61, 63, 89, 44, 78, 90, 9, 38, 41, 72, 75, 57, 9, 83, 53, 93, 54, 31, 12,
    ],
    [
        90, 14, 68, 9, 16, 50, 67, 40, 18, 83, 80, 28, 30, 72, 96, 61, 54, 6, 40, 3, 83,
    ],
    [
        55, 81, 98, 26, 0, 36, 92, 79, 55, 25, 68, 68, 31, 73, 28, 77, 14, 86, 93, 29, 59,
    ],
    [
        72, 39, 18, 62, 77, 93, 66, 49, 76, 70, 63, 86, 20, 41, 81, 74, 39, 65, 53, 92, 79,
    ],
    [
        6, 34, 81, 27, 99, 55, 99, 78, 56, 56, 52, 67, 29, 26, 83, 78, 58, 83, 41, 2, 17,
    ],
    [
        10, 24, 88, 59, 5, 44, 89, 34, 96, 53, 92, 73, 19, 76, 51, 23, 62, 64, 40, 63, 67,
    ],
    [
        21, 98, 12, 30, 97, 59, 79, 16, 18, 81, 76, 74, 14, 86, 61, 61, 27, 63, 20, 78, 80,
    ],
    [
        74, 20, 46, 99, 1, 19, 0, 18, 69, 45, 18, 69, 86, 89, 92, 39, 47, 77, 96, 25, 62,
    ],
    [
        60, 43, 44, 97, 74, 89, 65, 50, 38, 95, 73, 37, 57, 24, 81, 51, 74, 74, 75, 53, 32,
    ],
    [
        15, 43, 13, 24, 22, 66, 30, 5, 71, 52, 10, 98, 62, 76, 78, 49, 48, 58, 5, 83, 4,
    ],
    [
        89, 30, 37, 47, 90, 21, 13, 1, 38, 56, 32, 16, 79, 47, 36, 45, 97, 80, 21, 86, 76,
    ],
    [
        28, 45, 95, 46, 5, 31, 32, 35, 60, 18, 6, 74, 97, 42, 42, 92, 83, 52, 37, 5, 35,
    ],
    [
        45, 3, 17, 66, 91, 75, 3, 25, 48, 95, 41, 8, 15, 65, 70, 64, 64, 96, 91, 73, 47,
    ],
    [
        85, 36, 30, 25, 32, 79, 70, 36, 69, 57, 23, 38, 10, 3, 25, 18, 78, 83, 94, 39, 39,
    ],
    [
        2, 61, 50, 4, 4, 86, 70, 5, 64, 90, 75, 4, 53, 38, 22, 17, 27, 32, 58, 37, 26,
    ],
    [
        97, 64, 2, 6, 59, 37, 98, 4, 97, 7, 21, 49, 98, 47, 77, 85, 2, 53, 26, 10, 55,
    ],
    [
        59, 93, 94, 42, 25, 42, 26, 73, 73, 61, 43, 5, 99, 62, 48, 75, 43, 96, 12, 91, 46,
    ],
];

fn real(ctx: &Ctx<'_>, name: &str) -> Result<Expr, Error> {
    let reals = ctx.parse("Reals", ParseOptions::default())?;
    ctx.symbol(
        name,
        SymbolOptions {
            domain: Some(reals),
            ..SymbolOptions::default()
        },
    )
}

/// Solves the conjunction of `equations` (each `= 0`) for `unknowns`.
fn run(
    session: &Session<'_, '_>,
    equations: &[Expr],
    unknowns: &[Expr],
    method: SolveMethod,
) -> Result<String, Error> {
    let ctx = session.ctx();
    let zero = integer(ctx, 0)?;
    let mut parts = Vec::with_capacity(equations.len());
    for &e in equations {
        parts.push(ctx.construct_builtin(BuiltinFunction::Equal, &[e, zero])?);
    }
    let system = ctx.construct_builtin(BuiltinFunction::And, &parts)?;
    let options = SolveOptions {
        method,
        ..SolveOptions::default()
    };
    let result = session.measure(|| ctx.force(ctx.solve(system, unknowns, options)?))?;
    text(ctx, result)
}

/// `TimeSolve01` with `wy = 2`: the cubic through `(x0, y0_0)` and
/// `(x1, y1_0)` with slopes `y0_1` and `y1_1`, solved for its coefficients.
pub fn cubic_fit(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let c: Vec<Expr> = (0..4)
        .map(|o| real(ctx, &format!("c_{o}")))
        .collect::<Result<_, _>>()?;
    let mut equations = Vec::with_capacity(4);
    for i in 0..2 {
        for (point, values) in [("x0", "y0"), ("x1", "y1")] {
            let point = real(ctx, point)?;
            let value = real(ctx, &format!("{values}_{i}"))?;
            // The i-th derivative of Σ cₒ·xᵒ at the point.
            let mut terms = vec![ctx.multiply(integer(ctx, -1)?, value)?];
            for (o, &coefficient) in c.iter().enumerate().skip(i) {
                let factor = if i == 1 { o as i64 } else { 1 };
                let power = ctx.power(point, integer(ctx, (o - i) as i64)?)?;
                let term = ctx.multiply(integer(ctx, factor)?, coefficient)?;
                terms.push(ctx.multiply(term, power)?);
            }
            let mut sum = terms[0];
            for &term in &terms[1..] {
                sum = ctx.add(sum, term)?;
            }
            equations.push(sum);
        }
    }
    run(session, &equations, &c, SolveMethod::Auto)
}

/// The leading `n` rows of `M` against the unknowns `x0, …`, times `y`
/// when `symbol` is set.
fn rational_system(
    session: &Session<'_, '_>,
    n: usize,
    symbol_factor: bool,
    method: SolveMethod,
) -> Result<String, Error> {
    let ctx = session.ctx();
    let unknowns: Vec<Expr> = (0..n)
        .map(|i| symbol(ctx, &format!("x{i}")))
        .collect::<Result<_, _>>()?;
    let y = symbol(ctx, "y")?;
    let mut equations = Vec::with_capacity(n);
    for row in &M[..n] {
        let mut sum = integer(ctx, row[n])?;
        for (column, &unknown) in unknowns.iter().enumerate() {
            let term = ctx.multiply(integer(ctx, row[column])?, unknown)?;
            sum = ctx.add(sum, term)?;
        }
        if symbol_factor {
            sum = ctx.multiply(y, sum)?;
        }
        equations.push(sum);
    }
    run(session, &equations, &unknowns, method)
}

/// `xᵢ + yᵢ = 0`, `xᵢ − yᵢ + 1 = 0` for `i < n`, solved for `x…, y…`.
fn sparse_system(
    session: &Session<'_, '_>,
    n: usize,
    method: SolveMethod,
) -> Result<String, Error> {
    let ctx = session.ctx();
    let (xs, ys) = pairs(ctx, n)?;
    let mut equations = Vec::with_capacity(2 * n);
    for (&x, &y) in xs.iter().zip(&ys) {
        equations.push(ctx.add(x, y)?);
        let difference = ctx.add(x, ctx.multiply(integer(ctx, -1)?, y)?)?;
        equations.push(ctx.add(difference, integer(ctx, 1)?)?);
    }
    let unknowns: Vec<Expr> = xs.into_iter().chain(ys).collect();
    run(session, &equations, &unknowns, method)
}

/// `xᵢ² + yᵢ² − 1`, `xᵢ + yᵢ − 2` for `i < n`, solved for `x…, y…`.
fn sparse_polynomial_system(session: &Session<'_, '_>, n: usize) -> Result<String, Error> {
    let ctx = session.ctx();
    let (xs, ys) = pairs(ctx, n)?;
    let mut equations = Vec::with_capacity(2 * n);
    for (&x, &y) in xs.iter().zip(&ys) {
        let two = integer(ctx, 2)?;
        let squares = ctx.add(ctx.power(x, two)?, ctx.power(y, two)?)?;
        equations.push(ctx.add(squares, integer(ctx, -1)?)?);
        equations.push(ctx.add(ctx.add(x, y)?, integer(ctx, -2)?)?);
    }
    let unknowns: Vec<Expr> = xs.into_iter().chain(ys).collect();
    run(session, &equations, &unknowns, SolveMethod::Auto)
}

fn pairs(ctx: &Ctx<'_>, n: usize) -> Result<(Vec<Expr>, Vec<Expr>), Error> {
    let xs = (0..n)
        .map(|i| symbol(ctx, &format!("x{i}")))
        .collect::<Result<_, _>>()?;
    let ys = (0..n)
        .map(|i| symbol(ctx, &format!("y{i}")))
        .collect::<Result<_, _>>()?;
    Ok((xs, ys))
}

macro_rules! sized {
    ($($name:ident => $operation:ident($($argument:expr),*);)*) => {
        $(
            pub fn $name(session: &Session<'_, '_>) -> Result<String, Error> {
                $operation(session, $($argument),*)
            }
        )*
    };
}

sized! {
    rational_1 => rational_system(1, false, SolveMethod::Auto);
    rational_3 => rational_system(3, false, SolveMethod::Auto);
    rational_5 => rational_system(5, false, SolveMethod::Auto);
    rational_10 => rational_system(10, false, SolveMethod::Auto);
    rational_gauss_1 => rational_system(1, false, SolveMethod::Gauss);
    rational_gauss_3 => rational_system(3, false, SolveMethod::Gauss);
    rational_gauss_5 => rational_system(5, false, SolveMethod::Gauss);
    rational_gauss_10 => rational_system(10, false, SolveMethod::Gauss);
    rational_symbol_1 => rational_system(1, true, SolveMethod::Auto);
    rational_symbol_3 => rational_system(3, true, SolveMethod::Auto);
    rational_symbol_5 => rational_system(5, true, SolveMethod::Auto);
    rational_symbol_gauss_1 => rational_system(1, true, SolveMethod::Gauss);
    rational_symbol_gauss_3 => rational_system(3, true, SolveMethod::Gauss);
    rational_symbol_gauss_5 => rational_system(5, true, SolveMethod::Gauss);
    sparse_10 => sparse_system(10, SolveMethod::Auto);
    sparse_20 => sparse_system(20, SolveMethod::Auto);
    sparse_30 => sparse_system(30, SolveMethod::Auto);
    sparse_gauss_10 => sparse_system(10, SolveMethod::Gauss);
    sparse_gauss_20 => sparse_system(20, SolveMethod::Gauss);
    sparse_gauss_30 => sparse_system(30, SolveMethod::Gauss);
    sparse_polynomial_1 => sparse_polynomial_system(1);
    sparse_polynomial_2 => sparse_polynomial_system(2);
    sparse_polynomial_3 => sparse_polynomial_system(3);
}

/// The programs by workload id.
pub(crate) fn programs() -> Vec<(String, Program)> {
    const PREFIX: &str = "sympy-bench:benchmarks.solve:";
    let list: [(&str, Program); 24] = [
        ("TimeSolve01.time_solve[0]", cubic_fit),
        ("TimeRationalSystem.time_solve[0]", rational_1),
        ("TimeRationalSystem.time_solve[1]", rational_3),
        ("TimeRationalSystem.time_solve[2]", rational_5),
        ("TimeRationalSystem.time_solve[3]", rational_10),
        ("TimeRationalSystem.time_linsolve[0]", rational_gauss_1),
        ("TimeRationalSystem.time_linsolve[1]", rational_gauss_3),
        ("TimeRationalSystem.time_linsolve[2]", rational_gauss_5),
        ("TimeRationalSystem.time_linsolve[3]", rational_gauss_10),
        ("TimeRationalSystemSymbol.time_solve[0]", rational_symbol_1),
        ("TimeRationalSystemSymbol.time_solve[1]", rational_symbol_3),
        ("TimeRationalSystemSymbol.time_solve[2]", rational_symbol_5),
        (
            "TimeRationalSystemSymbol.time_linsolve[0]",
            rational_symbol_gauss_1,
        ),
        (
            "TimeRationalSystemSymbol.time_linsolve[1]",
            rational_symbol_gauss_3,
        ),
        (
            "TimeRationalSystemSymbol.time_linsolve[2]",
            rational_symbol_gauss_5,
        ),
        ("TimeSparseSystem.time_solve[0]", sparse_10),
        ("TimeSparseSystem.time_solve[1]", sparse_20),
        ("TimeSparseSystem.time_solve[2]", sparse_30),
        ("TimeSparseSystem.time_linsolve_eqs[0]", sparse_gauss_10),
        ("TimeSparseSystem.time_linsolve_eqs[1]", sparse_gauss_20),
        ("TimeSparseSystem.time_linsolve_eqs[2]", sparse_gauss_30),
        (
            "TimeSolveSparsePolySystem.time_solve[0]",
            sparse_polynomial_1,
        ),
        (
            "TimeSolveSparsePolySystem.time_solve[1]",
            sparse_polynomial_2,
        ),
        (
            "TimeSolveSparsePolySystem.time_solve[2]",
            sparse_polynomial_3,
        ),
    ];
    list.iter()
        .map(|&(id, program)| (format!("{PREFIX}{id}"), program))
        .collect()
}
