use std::sync::{Arc, OnceLock};

use verin_api::{PrintingOperations, ToTextForm, ToTextOptions};
use verin_execution::Run;
use verin_kernel::*;

/// Kernel, core functions, printing, and a few stand-in functions: `sin`,
/// the constant `pi`, `f` and `matrix` of any arity, and a decorated `g`.
pub fn registry() -> Arc<Registry> {
    static REGISTRY: OnceLock<Arc<Registry>> = OnceLock::new();
    REGISTRY
        .get_or_init(|| {
            let mut builder = RegistryBuilder::new();
            verin_core_functions::register(&mut builder).unwrap();
            verin_printing::register(&mut builder).unwrap();
            register_stand_ins(&mut builder);
            Arc::new(builder.finish(verin_printing::OPERATIONS).unwrap())
        })
        .clone()
}

pub fn function(name: &str, arity: Option<u32>, decorations: Decorations) -> FunctionDescriptor {
    FunctionDescriptor {
        name: name.into(),
        decorations,
        arity,
        properties: FunctionProperties::default(),
        construct: None,
        facts: Some(scalar),
    }
}

/// Stand-in functions are complex scalars, so products sort them.
fn scalar(_: &Ctx<'_>, _: FunctionId, _: &[Expr]) -> Facts {
    Facts {
        bits: FactBits(FactBits::SCALAR),
        ..Facts::default()
    }
}

pub fn register_stand_ins(builder: &mut RegistryBuilder) {
    builder
        .builtin_function(
            BuiltinFunction::Sin,
            function("sin", Some(1), Decorations::default()),
        )
        .unwrap();
    builder
        .function(function("arctan_xy", Some(2), Decorations::default()))
        .unwrap();
    builder
        .function(function("pi", Some(0), Decorations::default()))
        .unwrap();
    builder
        .function(function("Reals", Some(0), Decorations::default()))
        .unwrap();
    builder
        .function(function("f", None, Decorations::default()))
        .unwrap();
    builder
        .function(function("matrix", None, Decorations::default()))
        .unwrap();
    let hat = Decorations {
        over: vec![Mark::Hat],
        ..Decorations::default()
    };
    builder.function(function("g", Some(1), hat)).unwrap();
}

/// Runs `body` in a fresh workspace, measured and leak-checked.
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

pub fn line(ctx: &Ctx<'_>, e: Expr) -> String {
    ctx.to_text(e, ToTextOptions::default()).unwrap()
}

pub fn code(ctx: &Ctx<'_>, e: Expr) -> String {
    ctx.to_text(
        e,
        ToTextOptions {
            form: Some(ToTextForm::Code),
            ..Default::default()
        },
    )
    .unwrap()
}

pub fn latex(ctx: &Ctx<'_>, e: Expr) -> String {
    ctx.to_text(
        e,
        ToTextOptions {
            form: Some(ToTextForm::Latex),
            ..Default::default()
        },
    )
    .unwrap()
}

pub fn symbol(ctx: &Ctx<'_>, name: &str) -> Expr {
    ctx.symbol(name, SymbolOptions::default()).unwrap()
}

pub fn decorated(ctx: &Ctx<'_>, name: &str, decorations: Decorations) -> Expr {
    ctx.symbol(
        name,
        SymbolOptions {
            decorations,
            domain: None,
        },
    )
    .unwrap()
}

pub fn integer(ctx: &Ctx<'_>, value: i64) -> Expr {
    ctx.integer(Integer::from_i64(value)).unwrap()
}

pub fn fraction(ctx: &Ctx<'_>, numerator: i64, denominator: i64) -> Expr {
    divide(ctx, integer(ctx, numerator), integer(ctx, denominator))
}

pub fn add(ctx: &Ctx<'_>, terms: &[Expr]) -> Expr {
    ctx.construct_builtin(BuiltinFunction::Add, terms).unwrap()
}

pub fn multiply(ctx: &Ctx<'_>, factors: &[Expr]) -> Expr {
    ctx.construct_builtin(BuiltinFunction::Multiply, factors)
        .unwrap()
}

pub fn power(ctx: &Ctx<'_>, base: Expr, exponent: Expr) -> Expr {
    ctx.power(base, exponent).unwrap()
}

pub fn divide(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Expr {
    let reciprocal = power(ctx, b, integer(ctx, -1));
    multiply(ctx, &[a, reciprocal])
}

pub fn negate(ctx: &Ctx<'_>, a: Expr) -> Expr {
    multiply(ctx, &[integer(ctx, -1), a])
}

pub fn call(ctx: &Ctx<'_>, builtin: BuiltinFunction, arguments: &[Expr]) -> Expr {
    ctx.construct_builtin(builtin, arguments).unwrap()
}

pub fn named(ctx: &Ctx<'_>, name: &str, arguments: &[Expr]) -> Expr {
    let function = ctx
        .registry()
        .function(name)
        .or_else(|| ctx.registry().decorated_function(name, &hat()))
        .unwrap();
    ctx.construct(function, arguments).unwrap()
}

pub fn sin(ctx: &Ctx<'_>, a: Expr) -> Expr {
    call(ctx, BuiltinFunction::Sin, &[a])
}

pub fn pi(ctx: &Ctx<'_>) -> Expr {
    named(ctx, "pi", &[])
}

pub fn sqrt(ctx: &Ctx<'_>, a: Expr) -> Expr {
    power(ctx, a, fraction(ctx, 1, 2))
}

pub fn not_equal(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Expr {
    call(ctx, BuiltinFunction::NotEqual, &[a, b])
}

pub fn hat() -> Decorations {
    Decorations {
        over: vec![Mark::Hat],
        ..Decorations::default()
    }
}
