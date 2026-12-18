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

pub fn parse(ctx: &Ctx<'_>, text: &str) -> Expr {
    ctx.parse(text, ParseOptions::default()).unwrap()
}

pub fn text(ctx: &Ctx<'_>, e: Expr) -> String {
    ctx.to_text(e, ToTextOptions::default()).unwrap()
}

/// The printed roots of `polynomial` in `x`.
pub fn all_roots(ctx: &Ctx<'_>, polynomial: &str) -> Vec<String> {
    let p = parse(ctx, polynomial);
    let x = parse(ctx, "x");
    ctx.all_roots(p, x, AllRootsOptions::default())
        .unwrap()
        .into_iter()
        .map(|root| text(ctx, root))
        .collect()
}

pub fn root_of(ctx: &Ctx<'_>, polynomial: &str, index: i64) -> Result<Expr, Error> {
    let p = parse(ctx, polynomial);
    let x = parse(ctx, "x");
    ctx.root_of(p, x, &Integer::from_i64(index), RootOfOptions::default())
}
