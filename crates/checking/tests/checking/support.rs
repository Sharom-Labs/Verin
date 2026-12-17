use std::sync::Arc;

use cedar_api::{AssumeOptions, ConditionsOperations, SimplificationOperations, SimplifyOptions};
use cedar_execution::Run;
use cedar_kernel::*;

pub fn registry() -> Arc<Registry> {
    static REGISTRY: std::sync::OnceLock<Arc<Registry>> = std::sync::OnceLock::new();
    REGISTRY
        .get_or_init(|| {
            let mut builder = RegistryBuilder::new();
            cedar_core_functions::register(&mut builder).unwrap();
            cedar_sets::register(&mut builder).unwrap();
            cedar_elementary_functions::register(&mut builder).unwrap();
            cedar_conditions::register(&mut builder).unwrap();
            cedar_simplification::register(&mut builder).unwrap();
            cedar_rewriting::register(&mut builder).unwrap();
            cedar_algebra::register(&mut builder).unwrap();
            cedar_algebraic_numbers::register(&mut builder).unwrap();
            cedar_linear_algebra::register(&mut builder).unwrap();
            cedar_calculus::register(&mut builder).unwrap();
            cedar_solving::register(&mut builder).unwrap();
            cedar_integration::register(&mut builder).unwrap();
            cedar_units::register(&mut builder).unwrap();
            cedar_checking::register(&mut builder).unwrap();
            let operations = [
                cedar_conditions::OPERATIONS,
                &["simplify"],
                cedar_rewriting::OPERATION_NAMES,
                cedar_algebra::OPERATIONS,
                cedar_algebraic_numbers::OPERATIONS,
                cedar_linear_algebra::OPERATIONS,
                cedar_calculus::OPERATIONS,
                cedar_solving::OPERATIONS,
                cedar_integration::OPERATIONS,
                cedar_elementary_functions::OPERATIONS,
                cedar_units::OPERATIONS,
            ]
            .concat();
            Arc::new(builder.finish(&operations).unwrap())
        })
        .clone()
}

/// Runs `body` in a fresh, measured workspace.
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

pub fn fraction(ctx: &Ctx<'_>, numerator: i64, denominator: i64) -> Expr {
    let value = Rational::new(
        Integer::from_i64(numerator),
        Integer::from_i64(denominator),
        ctx.run(),
    )
    .unwrap();
    ctx.rational(value).unwrap()
}

pub fn symbol(ctx: &Ctx<'_>, name: &str) -> Expr {
    ctx.symbol(name, SymbolOptions::default()).unwrap()
}

/// A symbol declared in the standard set `domain`.
pub fn member(ctx: &Ctx<'_>, name: &str, domain: &str) -> Expr {
    let set = ctx
        .construct(ctx.registry().function(domain).unwrap(), &[])
        .unwrap();
    let options = SymbolOptions {
        domain: Some(set),
        ..SymbolOptions::default()
    };
    ctx.symbol(name, options).unwrap()
}

pub fn relation(ctx: &Ctx<'_>, function: BuiltinFunction, left: Expr, right: Expr) -> Expr {
    ctx.construct_builtin(function, &[left, right]).unwrap()
}

pub fn simplify(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.simplify(e, SimplifyOptions::default())
}

pub fn assume(ctx: &Ctx<'_>, e: Expr, condition: Expr) -> Result<Expr, Error> {
    ctx.assume(e, condition, AssumeOptions::default())
}

pub fn theorem(name: &str) -> RuleTheorem {
    RuleTheorem(name.to_string().into())
}

/// The theorems every step cites, in order.
pub fn cited(steps: &[ConstructionStep]) -> Vec<String> {
    steps
        .iter()
        .flat_map(|step| step.theorems.iter().map(|theorem| theorem.0.to_string()))
        .collect()
}
