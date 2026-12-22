use std::sync::Arc;

use crate::engine::*;

/// Runs `body` in a fresh, measured workspace on the process registry.
pub fn with_ctx<R>(body: impl FnOnce(&Ctx<'_>) -> Result<R, Error>) -> R {
    let test = verin_test_support::start();
    let workspace = Workspace::new(crate::engine::registry());
    test.track_engine_memory(workspace.engine_memory());
    let run = Run::unlimited();
    let result = workspace
        .run(Arc::new(Settings::default()), &run, body)
        .unwrap();
    drop(workspace);
    test.finish();
    result
}

/// Runs `body` in a fresh workspace without measuring (property tests).
pub fn with_plain_ctx<R>(body: impl FnOnce(&Ctx<'_>) -> Result<R, Error>) -> R {
    let workspace = Workspace::new(crate::engine::registry());
    let run = Run::unlimited();
    workspace
        .run(Arc::new(Settings::default()), &run, body)
        .unwrap()
}

pub fn parse(ctx: &Ctx<'_>, text: &str) -> Expr {
    ctx.parse(text, ParseOptions::default()).unwrap()
}

pub fn text(ctx: &Ctx<'_>, e: Expr) -> String {
    ctx.to_text(e, ToTextOptions::default()).unwrap()
}

/// The matrix with these rows, each entry parsed.
pub fn matrix(ctx: &Ctx<'_>, rows: &[&[&str]]) -> Expr {
    let rows: Vec<Vec<Expr>> = rows
        .iter()
        .map(|row| row.iter().map(|entry| parse(ctx, entry)).collect())
        .collect();
    ctx.matrix(&rows, MatrixOptions::default()).unwrap()
}

pub fn integers(ctx: &Ctx<'_>, rows: &[&[i64]]) -> Expr {
    let rows: Vec<Vec<Expr>> = rows
        .iter()
        .map(|row| {
            row.iter()
                .map(|&entry| ctx.integer(Integer::from_i64(entry)).unwrap())
                .collect()
        })
        .collect();
    ctx.matrix(&rows, MatrixOptions::default()).unwrap()
}

pub fn determinant(ctx: &Ctx<'_>, m: Expr) -> Result<Expr, Error> {
    ctx.force(ctx.determinant(m, DeterminantOptions::default())?)
}

pub fn inverse(ctx: &Ctx<'_>, m: Expr) -> Result<Expr, Error> {
    ctx.force(ctx.inverse(m, InverseOptions::default())?)
}

pub fn product(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    ctx.matrix_multiply(a, b, MatrixMultiplyOptions::default())
}

pub fn solve(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    ctx.linear_solve(a, b, LinearSolveOptions::default())
}

pub fn row_reduce(ctx: &Ctx<'_>, m: Expr) -> Result<Expr, Error> {
    let reduction = ctx.row_reduce(m, RowReduceOptions::default())?;
    ctx.row_reduction_matrix(reduction, Default::default())
}

pub fn rank(ctx: &Ctx<'_>, m: Expr) -> Result<i64, Error> {
    Ok(text(ctx, ctx.rank(m, RankOptions::default())?)
        .parse()
        .unwrap())
}

pub fn null_space(ctx: &Ctx<'_>, m: Expr) -> Result<Vec<Expr>, Error> {
    let space = ctx.null_space(m, NullSpaceOptions::default())?;
    ctx.basis(space, Default::default())
}

pub fn shown(ctx: &Ctx<'_>, items: &[Expr]) -> Vec<String> {
    items.iter().map(|&e| text(ctx, e)).collect()
}

pub fn kind(error: Error) -> ErrorKind {
    error.kind
}

pub fn power(ctx: &Ctx<'_>, m: Expr, exponent: i64) -> Result<Expr, Error> {
    ctx.force(ctx.matrix_power(
        m,
        &Integer::from_i64(exponent),
        MatrixPowerOptions::default(),
    )?)
}

pub fn echelon_form(ctx: &Ctx<'_>, m: Expr) -> Result<Expr, Error> {
    ctx.force(ctx.echelon_form(m, EchelonFormOptions::default())?)
}

pub fn cofactor(ctx: &Ctx<'_>, m: Expr, row: i64, column: i64) -> Result<Expr, Error> {
    ctx.cofactor(
        m,
        &Integer::from_i64(row),
        &Integer::from_i64(column),
        CofactorOptions::default(),
    )
}

pub fn adjugate(ctx: &Ctx<'_>, m: Expr) -> Result<Expr, Error> {
    ctx.force(ctx.adjugate(m, AdjugateOptions::default())?)
}

pub fn cofactor_matrix(ctx: &Ctx<'_>, m: Expr) -> Result<Expr, Error> {
    ctx.force(ctx.cofactor_matrix(m, CofactorMatrixOptions::default())?)
}

pub fn is_nilpotent(ctx: &Ctx<'_>, m: Expr) -> Result<Expr, Error> {
    ctx.is_nilpotent(m, IsNilpotentOptions::default())
}
