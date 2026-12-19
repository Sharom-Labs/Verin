use std::sync::Arc;

use verin::*;

/// Runs `body` in a fresh workspace on the process registry, measured and
/// leak-checked.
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

pub fn symbol(ctx: &Ctx<'_>, name: &str) -> Result<Expr, Error> {
    ctx.symbol(name, SymbolOptions::default())
}

pub fn integer(ctx: &Ctx<'_>, value: i64) -> Result<Expr, Error> {
    ctx.integer(Integer::from_i64(value))
}

/// The owner and generator are scoped values, not independently parseable.
pub fn reachability_ring(ctx: &Ctx<'_>) -> Result<Vec<Expr>, Error> {
    ctx.polynomial_ring(
        "reachability_ring_x",
        ctx.parse("Rationals", Default::default())?,
        Default::default(),
    )
}
