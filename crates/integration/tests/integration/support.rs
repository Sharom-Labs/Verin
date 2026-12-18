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

pub fn integrate_with(ctx: &Ctx<'_>, e: Expr, variable: &str, method: &str) -> Result<Expr, Error> {
    let variable = parse(ctx, variable);
    let method = match method {
        "power_rule" => IntegrateMethod::PowerRule,
        "risch" => IntegrateMethod::Risch,
        "hermite" => IntegrateMethod::Hermite,
        "rubi" => IntegrateMethod::Rubi,
        _ => IntegrateMethod::Auto,
    };
    ctx.force(ctx.integrate(
        e,
        variable,
        IntegrateOptions {
            method,
            ..Default::default()
        },
    )?)
}

/// The text of `∫ input d(variable)` with `symbols` declared first.
pub fn integral_declared(symbols: &[(&str, &str)], input: &str, variable: &str) -> String {
    with_ctx(|ctx| {
        declare(ctx, symbols);
        let e = parse(ctx, input);
        Ok(text(ctx, integrate_with(ctx, e, variable, "auto")?))
    })
}

/// The text of `∫ input dx`, `x` complex.
pub fn integral(input: &str) -> String {
    integral_declared(&[], input, "x")
}

/// The text of `∫ input dx` for a real `x`.
pub fn real_integral(input: &str) -> String {
    integral_declared(&[("x", "Reals")], input, "x")
}

/// The evidence level of the result of `∫ input dx` (with `symbols`).
pub fn evidence(symbols: &[(&str, &str)], input: &str) -> EvidenceLevel {
    with_plain_ctx(|ctx| {
        declare(ctx, symbols);
        let e = parse(ctx, input);
        let x = parse(ctx, "x");
        let result = integrate_with(ctx, e, "x", "auto")?;
        let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
        check(
            ctx,
            &[Value::Expr(e), Value::Expr(x), Value::Text("auto".into())],
            &Value::Expr(result),
        )
    })
}
