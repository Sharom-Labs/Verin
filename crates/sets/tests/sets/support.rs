use std::sync::Arc;

use cedar_execution::Run;
use cedar_kernel::*;

pub fn registry() -> Arc<Registry> {
    let mut builder = RegistryBuilder::new();
    cedar_core_functions::register(&mut builder).unwrap();
    cedar_sets::register(&mut builder).unwrap();
    Arc::new(builder.finish(&[]).unwrap())
}

/// Runs `body` in a fresh, measured workspace with core functions and sets.
pub fn with_ctx<R>(body: impl FnOnce(&Ctx<'_>) -> Result<R, Error>) -> R {
    let test = cedar_test_support::start();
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

pub fn int(ctx: &Ctx<'_>, value: i64) -> Expr {
    ctx.integer(Integer::from_i64(value)).unwrap()
}

pub fn set(ctx: &Ctx<'_>, name: &str) -> Expr {
    let function = ctx.registry().function(name).unwrap();
    ctx.construct(function, &[]).unwrap()
}

pub fn flag(ctx: &Ctx<'_>, open: bool) -> Expr {
    let constant = if open {
        BuiltinFunction::True
    } else {
        BuiltinFunction::False
    };
    ctx.construct_builtin(constant, &[]).unwrap()
}

pub fn interval(
    ctx: &Ctx<'_>,
    start: Expr,
    end: Expr,
    left_open: bool,
    right_open: bool,
) -> Result<Expr, Error> {
    let function = ctx.registry().function("Interval").unwrap();
    ctx.construct(
        function,
        &[start, end, flag(ctx, left_open), flag(ctx, right_open)],
    )
}

/// A symbol declared with `domain`.
pub fn member(ctx: &Ctx<'_>, name: &str, domain: Expr) -> Result<Expr, Error> {
    ctx.symbol(
        name,
        SymbolOptions {
            domain: Some(domain),
            ..SymbolOptions::default()
        },
    )
}

pub fn has(ctx: &Ctx<'_>, e: Expr, bits: u32) -> bool {
    ctx.facts(e).unwrap().bits.0 & bits == bits
}

pub fn in_set(ctx: &Ctx<'_>, e: Expr, standard: u16) -> bool {
    ctx.facts(e).unwrap().domain.standard.0 & standard == standard
}
