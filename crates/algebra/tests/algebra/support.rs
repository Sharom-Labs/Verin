use std::sync::Arc;

use verin_api::*;
use verin_execution::Run;
use verin_kernel::*;

/// Cached: generated operation handles remember the registry they last
/// resolved against, so tests share one registry per kind.
pub fn registry() -> Arc<Registry> {
    static REGISTRY: std::sync::OnceLock<Arc<Registry>> = std::sync::OnceLock::new();
    REGISTRY.get_or_init(build_registry).clone()
}

fn build_registry() -> Arc<Registry> {
    let mut builder = RegistryBuilder::new();
    verin_core_functions::register(&mut builder).unwrap();
    verin_elementary_functions::register(&mut builder).unwrap();
    verin_sets::register(&mut builder).unwrap();
    verin_printing::register(&mut builder).unwrap();
    verin_parsing::register(&mut builder).unwrap();
    verin_algebra::register(&mut builder).unwrap();
    // Algebra dispatches exact closed-coefficient decisions to this service.
    verin_checking::register(&mut builder).unwrap();
    let mut operations = verin_printing::OPERATIONS.to_vec();
    operations.extend_from_slice(verin_parsing::OPERATIONS);
    operations.extend_from_slice(verin_algebra::OPERATIONS);
    operations.extend_from_slice(verin_elementary_functions::OPERATIONS);
    Arc::new(builder.finish(&operations).unwrap())
}

/// Runs `body` in a fresh, measured workspace.
pub fn with_ctx<R>(body: impl FnOnce(&Ctx<'_>) -> Result<R, Error>) -> R {
    let test = verin_test_support::start();
    let workspace = Workspace::new(registry());
    test.track_engine_memory(workspace.engine_memory());
    let run = Run::unlimited();
    let result = workspace
        .run(Arc::new(Settings::default()), &run, body)
        .unwrap();
    drop(workspace);
    test.finish();
    result
}

/// The registry with `verin-checking`'s certificate kinds and checkers.
pub fn checked_registry() -> Arc<Registry> {
    static REGISTRY: std::sync::OnceLock<Arc<Registry>> = std::sync::OnceLock::new();
    REGISTRY.get_or_init(build_checked_registry).clone()
}

fn build_checked_registry() -> Arc<Registry> {
    let mut builder = RegistryBuilder::new();
    verin_core_functions::register(&mut builder).unwrap();
    verin_elementary_functions::register(&mut builder).unwrap();
    verin_sets::register(&mut builder).unwrap();
    verin_printing::register(&mut builder).unwrap();
    verin_parsing::register(&mut builder).unwrap();
    verin_algebra::register(&mut builder).unwrap();
    verin_conditions::register(&mut builder).unwrap();
    verin_rewriting::register(&mut builder).unwrap();
    verin_simplification::register(&mut builder).unwrap();
    verin_checking::register(&mut builder).unwrap();
    let operations = [
        verin_printing::OPERATIONS,
        verin_parsing::OPERATIONS,
        verin_simplification::OPERATIONS,
        verin_algebra::OPERATIONS,
        verin_conditions::OPERATIONS,
        verin_rewriting::OPERATION_NAMES,
        verin_elementary_functions::OPERATIONS,
    ]
    .concat();
    Arc::new(builder.finish(&operations).unwrap())
}

/// Runs `body` in a fresh, measured workspace whose registry has the
/// checkers.
pub fn with_checked_ctx<R>(body: impl FnOnce(&Ctx<'_>) -> Result<R, Error>) -> R {
    let test = verin_test_support::start();
    let workspace = Workspace::new(checked_registry());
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
    let workspace = Workspace::new(registry());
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

pub fn expand(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.force(ctx.expand(e, ExpandOptions::default())?)
}

pub fn factor(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.factor(e, FactorOptions::default())
}

pub fn cancel(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.cancel(e, CancelOptions::default())
}

pub fn together(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.together(e, TogetherOptions::default())
}

pub fn gcd(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    ctx.gcd(a, b, GcdOptions::default())
}

/// Parses `input`, applies `operation`, and prints the result.
pub fn after(input: &str, operation: fn(&Ctx<'_>, Expr) -> Result<Expr, Error>) -> String {
    with_ctx(|ctx| {
        let e = parse(ctx, input);
        Ok(text(ctx, operation(ctx, e)?))
    })
}
