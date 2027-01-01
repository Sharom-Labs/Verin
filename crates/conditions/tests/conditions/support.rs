use std::sync::Arc;

use verin_api::{AssumeOptions, ConditionsOperations};
use verin_execution::Run;
use verin_kernel::*;

pub fn registry() -> Arc<Registry> {
    let mut builder = RegistryBuilder::new();
    verin_core_functions::register(&mut builder).unwrap();
    verin_sets::register(&mut builder).unwrap();
    verin_conditions::register(&mut builder).unwrap();
    // Calls that bind symbols, as calculus and solving register them.
    for (name, binding, keeps_argument_guards) in [
        ("limit", SymbolBinding::Second { fewest: 3, most: 4 }, true),
        ("integral", SymbolBinding::Antiderivative, true),
        ("solve", SymbolBinding::SecondTuple, true),
        ("any_root", SymbolBinding::SecondTuple, false),
    ] {
        let properties = FunctionProperties {
            keeps_argument_guards,
            binds_symbols: Some(binding),
            ..FunctionProperties::default()
        };
        builder
            .function(FunctionDescriptor {
                name: name.into(),
                decorations: Decorations::default(),
                arity: None,
                properties,
                construct: None,
                facts: None,
            })
            .unwrap();
    }
    Arc::new(builder.finish(verin_conditions::OPERATIONS).unwrap())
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

pub fn assume(ctx: &Ctx<'_>, e: Expr, condition: Expr) -> Result<Expr, Error> {
    ctx.assume(e, condition, AssumeOptions::default())
}

pub fn int(ctx: &Ctx<'_>, value: i64) -> Expr {
    ctx.integer(Integer::from_i64(value)).unwrap()
}

pub fn half(ctx: &Ctx<'_>) -> Expr {
    let value = Rational::new(Integer::ONE, Integer::from_i64(2), ctx.run()).unwrap();
    ctx.rational(value).unwrap()
}

pub fn symbol(ctx: &Ctx<'_>, name: &str) -> Expr {
    ctx.symbol(name, SymbolOptions::default()).unwrap()
}

pub fn set(ctx: &Ctx<'_>, name: &str) -> Expr {
    let function = ctx.registry().function(name).unwrap();
    ctx.construct(function, &[]).unwrap()
}

pub fn call(ctx: &Ctx<'_>, name: &str, arguments: &[Expr]) -> Result<Expr, Error> {
    ctx.construct(ctx.registry().function(name).unwrap(), arguments)
}

/// A symbol declared in the standard set `domain`.
pub fn member(ctx: &Ctx<'_>, name: &str, domain: &str) -> Expr {
    let options = SymbolOptions {
        domain: Some(set(ctx, domain)),
        ..SymbolOptions::default()
    };
    ctx.symbol(name, options).unwrap()
}

pub fn relation(ctx: &Ctx<'_>, function: BuiltinFunction, left: Expr, right: Expr) -> Expr {
    ctx.construct_builtin(function, &[left, right]).unwrap()
}

/// `sqrt(e**2)`, written as `(e**2)**(1/2)`.
pub fn root_of_square(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.power(ctx.power(e, int(ctx, 2))?, half(ctx))
}

/// `e / e`, written as `e * e**-1`.
pub fn quotient(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.multiply(e, ctx.power(e, int(ctx, -1))?)
}

/// The value and the guards of `e`.
pub fn parts(ctx: &Ctx<'_>, e: Expr) -> (Expr, Vec<Expr>) {
    match ctx.view(e).unwrap() {
        NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
        _ => (e, Vec::new()),
    }
}

pub fn is_undefined(result: Result<Expr, Error>) -> bool {
    matches!(
        result,
        Err(Error {
            kind: ErrorKind::Undefined { .. },
            ..
        })
    )
}
