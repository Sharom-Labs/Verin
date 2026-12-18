use std::sync::{Arc, OnceLock};

use verin_api::{ParseOptions, ParsingOperations, PrintingOperations, ToTextOptions};
use verin_execution::Run;
use verin_kernel::*;

/// Kernel, core functions, printing, parsing, and stand-ins: `sin`, the
/// constant `pi`, `f` of any arity, and `for_all`-style names come from core.
pub fn registry() -> Arc<Registry> {
    static REGISTRY: OnceLock<Arc<Registry>> = OnceLock::new();
    REGISTRY
        .get_or_init(|| {
            let mut builder = RegistryBuilder::new();
            verin_core_functions::register(&mut builder).unwrap();
            verin_printing::register(&mut builder).unwrap();
            verin_parsing::register(&mut builder).unwrap();
            for (name, arity) in [
                ("sin", Some(1)),
                ("pi", Some(0)),
                ("f", None),
                ("Reals", Some(0)),
            ] {
                let descriptor = FunctionDescriptor {
                    name: name.into(),
                    decorations: Decorations::default(),
                    arity,
                    properties: FunctionProperties::default(),
                    construct: None,
                    facts: Some(scalar),
                };
                if name == "sin" {
                    builder
                        .builtin_function(BuiltinFunction::Sin, descriptor)
                        .unwrap();
                } else {
                    builder.function(descriptor).unwrap();
                }
            }
            Arc::new(
                builder
                    .finish(&[verin_parsing::OPERATIONS, verin_printing::OPERATIONS].concat())
                    .unwrap(),
            )
        })
        .clone()
}

/// Stand-in functions are complex scalars, so products sort them.
fn scalar(_: &Ctx<'_>, _: FunctionId, _: &[Expr]) -> Facts {
    Facts {
        bits: FactBits(FactBits::SCALAR),
        ..Facts::default()
    }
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

pub fn parse(ctx: &Ctx<'_>, text: &str) -> Expr {
    match ctx.parse(text, ParseOptions::default()) {
        Ok(e) => e,
        Err(error) => panic!("parse({text:?}) failed: {}", error.message),
    }
}

pub fn parse_held(ctx: &Ctx<'_>, text: &str) -> Expr {
    ctx.parse(
        text,
        ParseOptions {
            hold: true,
            ..Default::default()
        },
    )
    .unwrap()
}

pub fn parse_error(ctx: &Ctx<'_>, text: &str) -> Error {
    match ctx.parse(text, ParseOptions::default()) {
        Ok(e) => panic!("parse({text:?}) gave {} instead of an error", line(ctx, e)),
        Err(error) => error,
    }
}

pub fn line(ctx: &Ctx<'_>, e: Expr) -> String {
    ctx.to_text(e, ToTextOptions::default()).unwrap()
}

pub fn symbol(ctx: &Ctx<'_>, name: &str) -> Expr {
    ctx.symbol(name, SymbolOptions::default()).unwrap()
}

pub fn integer(ctx: &Ctx<'_>, value: i64) -> Expr {
    ctx.integer(Integer::from_i64(value)).unwrap()
}

pub fn call(ctx: &Ctx<'_>, builtin: BuiltinFunction, arguments: &[Expr]) -> Expr {
    ctx.construct_builtin(builtin, arguments).unwrap()
}

pub fn named(ctx: &Ctx<'_>, name: &str, arguments: &[Expr]) -> Expr {
    let function = ctx.registry().function(name).unwrap();
    ctx.construct(function, arguments).unwrap()
}

pub fn add(ctx: &Ctx<'_>, terms: &[Expr]) -> Expr {
    call(ctx, BuiltinFunction::Add, terms)
}

pub fn multiply(ctx: &Ctx<'_>, factors: &[Expr]) -> Expr {
    call(ctx, BuiltinFunction::Multiply, factors)
}

pub fn power(ctx: &Ctx<'_>, base: Expr, exponent: Expr) -> Expr {
    ctx.power(base, exponent).unwrap()
}

pub fn divide(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Expr {
    let reciprocal = power(ctx, b, integer(ctx, -1));
    multiply(ctx, &[a, reciprocal])
}

pub fn fraction(ctx: &Ctx<'_>, numerator: i64, denominator: i64) -> Expr {
    divide(ctx, integer(ctx, numerator), integer(ctx, denominator))
}

pub fn negate(ctx: &Ctx<'_>, a: Expr) -> Expr {
    multiply(ctx, &[integer(ctx, -1), a])
}

pub fn hold(ctx: &Ctx<'_>, a: Expr) -> Expr {
    call(ctx, BuiltinFunction::Hold, &[a])
}
