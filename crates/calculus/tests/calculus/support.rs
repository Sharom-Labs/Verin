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

pub fn derivative_of(ctx: &Ctx<'_>, e: Expr, variable: &str, order: i64) -> Result<Expr, Error> {
    let variable = parse(ctx, variable);
    let options = DerivativeOptions {
        order: Integer::from_i64(order),
        ..Default::default()
    };
    ctx.force(ctx.derivative(e, variable, options)?)
}

/// The text of the `order`-th derivative of `input` with respect to `variable`.
pub fn derivative(input: &str, variable: &str, order: i64) -> String {
    with_ctx(|ctx| {
        let e = parse(ctx, input);
        Ok(text(ctx, derivative_of(ctx, e, variable, order)?))
    })
}

/// Declares each `(name, set)` symbol, so parsing reuses it.
pub fn declare(ctx: &Ctx<'_>, symbols: &[(&str, &str)]) {
    for &(name, set) in symbols {
        let options = SymbolOptions {
            domain: Some(parse(ctx, set)),
            ..SymbolOptions::default()
        };
        ctx.symbol(name, options).unwrap();
    }
}

/// [`derivative`] with the symbols `symbols` declared first.
pub fn derivative_declared(
    symbols: &[(&str, &str)],
    input: &str,
    variable: &str,
    order: i64,
) -> String {
    with_ctx(|ctx| {
        declare(ctx, symbols);
        let e = parse(ctx, input);
        Ok(text(ctx, derivative_of(ctx, e, variable, order)?))
    })
}

/// [`derivative`] along the real variable `x`.
pub fn real_derivative(input: &str, order: i64) -> String {
    derivative_declared(&[("x", "Reals")], input, "x", order)
}

/// The error kind of differentiating `input`.
pub fn derivative_error(input: &str, variable: &str) -> ErrorKind {
    with_ctx(|ctx| {
        let e = parse(ctx, input);
        Ok(derivative_of(ctx, e, variable, 1).unwrap_err().kind)
    })
}

/// The matrix with these rows, each entry parsed.
pub fn matrix(ctx: &Ctx<'_>, rows: &[&[&str]]) -> Expr {
    let rows: Vec<Vec<Expr>> = rows
        .iter()
        .map(|row| row.iter().map(|entry| parse(ctx, entry)).collect())
        .collect();
    ctx.matrix(&rows, MatrixOptions::default()).unwrap()
}

pub fn jacobian(ctx: &Ctx<'_>, m: Expr, variables: &[&str]) -> Result<Expr, Error> {
    let variables: Vec<Expr> = variables.iter().map(|v| parse(ctx, v)).collect();
    ctx.force(ctx.jacobian(m, &variables, JacobianOptions::default())?)
}

/// Declares the undefined function `name` (`Function(name)` in Python): a
/// symbol in `Functions(codomain, arity)`, with `tuple()` for any arity.
pub fn function(ctx: &Ctx<'_>, name: &str, arity: Option<i64>, codomain: &str) -> Expr {
    let codomain = parse(ctx, codomain);
    let arity = match arity {
        Some(n) => ctx.integer(Integer::from_i64(n)).unwrap(),
        None => ctx.construct_builtin(BuiltinFunction::Tuple, &[]).unwrap(),
    };
    let space = ctx.registry().function("Functions").unwrap();
    let domain = ctx.construct(space, &[codomain, arity]).unwrap();
    ctx.symbol(
        name,
        SymbolOptions {
            domain: Some(domain),
            ..SymbolOptions::default()
        },
    )
    .unwrap()
}
