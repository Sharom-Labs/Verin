//! Matrix powers from SymPy's benchmark suite: `slow_benchmarks/matrices.py`
//! (`TimePow4`, `TimePow16` on its `6 × 6` matrices `A` to `D`) and
//! `benchmarks/matrices.py` (`TimeMatrixPower`: fourth powers of `8 × 8`
//! matrices). Matrices are built in setup, as the originals build them at
//! import time.

use verin::*;

use super::linear_algebra::{parsed, rows_of, six};
use super::{integer, symbol, text};
use crate::session::{Program, Session};

/// `TimeMatrixPower.Case3`: the full `8 × 8` complex matrix.
const CASE_3: [[&str; 8]; 8] = [
    [
        "-3/4",
        "45/32 - 37*I/16",
        "1/4 + I/2",
        "-129/64 - 9*I/64",
        "1/4 - 5*I/16",
        "65/128 + 87*I/64",
        "-9/32 - I/16",
        "183/256 - 97*I/128",
    ],
    [
        "-149/64 + 49*I/32",
        "-177/128 - 1369*I/128",
        "125/64 + 87*I/64",
        "-2063/256 + 541*I/128",
        "85/256 - 33*I/16",
        "805/128 + 2415*I/512",
        "-219/128 + 115*I/256",
        "6301/4096 - 6609*I/1024",
    ],
    [
        "1/2 - I",
        "9/4 + 55*I/16",
        "-3/4",
        "45/32 - 37*I/16",
        "1/4 + I/2",
        "-129/64 - 9*I/64",
        "1/4 - 5*I/16",
        "65/128 + 87*I/64",
    ],
    [
        "-5/8 - 39*I/16",
        "2473/256 + 137*I/64",
        "-149/64 + 49*I/32",
        "-177/128 - 1369*I/128",
        "125/64 + 87*I/64",
        "-2063/256 + 541*I/128",
        "85/256 - 33*I/16",
        "805/128 + 2415*I/512",
    ],
    [
        "1 + I",
        "-19/4 + 5*I/4",
        "1/2 - I",
        "9/4 + 55*I/16",
        "-3/4",
        "45/32 - 37*I/16",
        "1/4 + I/2",
        "-129/64 - 9*I/64",
    ],
    [
        "21/8 + I",
        "-537/64 + 143*I/16",
        "-5/8 - 39*I/16",
        "2473/256 + 137*I/64",
        "-149/64 + 49*I/32",
        "-177/128 - 1369*I/128",
        "125/64 + 87*I/64",
        "-2063/256 + 541*I/128",
    ],
    [
        "-2",
        "17/4 - 13*I/2",
        "1 + I",
        "-19/4 + 5*I/4",
        "1/2 - I",
        "9/4 + 55*I/16",
        "-3/4",
        "45/32 - 37*I/16",
    ],
    [
        "1/4 + 13*I/4",
        "-825/64 - 147*I/32",
        "21/8 + I",
        "-537/64 + 143*I/16",
        "-5/8 - 39*I/16",
        "2473/256 + 137*I/64",
        "-149/64 + 49*I/32",
        "-177/128 - 1369*I/128",
    ],
];

fn measured_power(session: &Session<'_, '_>, matrix: Expr, exponent: i64) -> Result<String, Error> {
    let ctx = session.ctx();
    let exponent = Integer::from_i64(exponent);
    let result = session.measure(|| {
        ctx.force(ctx.matrix_power(matrix, &exponent, MatrixPowerOptions::default())?)
    })?;
    text(ctx, result)
}

fn suite_power(session: &Session<'_, '_>, letter: char, exponent: i64) -> Result<String, Error> {
    let matrix = six(session.ctx(), letter)?;
    measured_power(session, matrix, exponent)
}

/// `Matrix(8, 8, [n + 1] * 64)` (`shift` false) or `[n + i for i in
/// range(64)]` (`shift` true).
fn case(session: &Session<'_, '_>, shift: bool) -> Result<String, Error> {
    let ctx = session.ctx();
    let n = symbol(ctx, "n")?;
    let mut rows = Vec::with_capacity(8);
    for row in 0..8 {
        let mut entries = Vec::with_capacity(8);
        for column in 0..8 {
            let offset = if shift { 8 * row + column } else { 1 };
            entries.push(ctx.add(n, integer(ctx, offset)?)?);
        }
        rows.push(entries);
    }
    let matrix = ctx.matrix(&rows, MatrixOptions::default())?;
    measured_power(session, matrix, 4)
}

pub fn case_1(session: &Session<'_, '_>) -> Result<String, Error> {
    case(session, false)
}

pub fn case_2(session: &Session<'_, '_>) -> Result<String, Error> {
    case(session, true)
}

pub fn case_3(session: &Session<'_, '_>) -> Result<String, Error> {
    let matrix = parsed(session.ctx(), &rows_of(&CASE_3))?;
    measured_power(session, matrix, 4)
}

macro_rules! by_letter {
    ($($name:ident => ($letter:literal, $exponent:literal);)*) => {
        $(
            pub fn $name(session: &Session<'_, '_>) -> Result<String, Error> {
                suite_power(session, $letter, $exponent)
            }
        )*
    };
}

by_letter! {
    fourth_a => ('A', 4);
    fourth_b => ('B', 4);
    fourth_c => ('C', 4);
    fourth_d => ('D', 4);
    sixteenth_a => ('A', 16);
    sixteenth_b => ('B', 16);
    sixteenth_c => ('C', 16);
    sixteenth_d => ('D', 16);
}

/// The programs by workload id.
pub(crate) fn programs() -> Vec<(String, Program)> {
    const SLOW: &str = "sympy-bench:slow_benchmarks.matrices:";
    const FAST: &str = "sympy-bench:benchmarks.matrices:TimeMatrixPower.";
    let mut all: Vec<(String, Program)> = Vec::new();
    let classes: [(&str, [Program; 4]); 2] = [
        ("TimePow4", [fourth_a, fourth_b, fourth_c, fourth_d]),
        (
            "TimePow16",
            [sixteenth_a, sixteenth_b, sixteenth_c, sixteenth_d],
        ),
    ];
    for (class, programs) in classes {
        for (letter, program) in ["A", "B", "C", "D"].iter().zip(programs) {
            all.push((format!("{SLOW}{class}.time_{letter}[0]"), program));
        }
    }
    all.push((format!("{FAST}time_Case1[0]"), case_1));
    all.push((format!("{FAST}time_Case2[0]"), case_2));
    all.push((format!("{FAST}time_Case3[0]"), case_3));
    all
}
