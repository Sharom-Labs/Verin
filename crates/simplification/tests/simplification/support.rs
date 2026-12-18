use std::sync::Arc;

use verin::*;

/// Runs `body` in a fresh, measured workspace on the process registry.
pub fn with_ctx<R>(body: impl FnOnce(&Ctx<'_>) -> Result<R, Error>) -> R {
    let test = verin_test_support::start();
    let workspace = Workspace::new(verin::registry());
    test.track_engine_memory(workspace.engine_memory());
    let run = Run::unlimited();
    let result = workspace
        .run(Arc::new(Settings::default()), &run, body)
        .unwrap();
    drop(workspace);
    test.finish();
    result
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

pub fn methods(names: &[&str]) -> Option<Vec<String>> {
    Some(names.iter().map(|n| n.to_string()).collect())
}

/// `input` simplified with `options`, as text, with `symbols` declared.
pub fn simplified_with(symbols: &[(&str, &str)], input: &str, options: SimplifyOptions) -> String {
    with_ctx(|ctx| {
        declare(ctx, symbols);
        let result = ctx.simplify(parse(ctx, input), options)?;
        Ok(text(ctx, result))
    })
}

pub fn simplified(symbols: &[(&str, &str)], input: &str) -> String {
    simplified_with(symbols, input, SimplifyOptions::default())
}
