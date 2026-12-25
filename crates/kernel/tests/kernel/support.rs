use std::sync::Arc;

use verin_arithmetic::Integer;
use verin_execution::Run;
use verin_kernel::*;

/// Toy rule for Multiply: `a * a**-1` becomes `1` and requires `a ≠ 0`.
fn toy_multiply(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let args = c.arguments().to_vec();
    if args.len() == 2 {
        for (a, b) in [(args[0], args[1]), (args[1], args[0])] {
            if let NodeView::Call {
                function,
                arguments,
            } = ctx.view(b)?
                && function == BuiltinFunction::Power.id()
                && arguments[0] == a
                && arguments[1] == ctx.integer(Integer::from_i64(-1))?
            {
                let zero = ctx.integer(Integer::ZERO)?;
                let condition = ctx.construct_builtin(BuiltinFunction::NotEqual, &[a, zero])?;
                c.require(condition);
                return Ok(RuleOutcome::Replace(ctx.integer(Integer::ONE)?));
            }
        }
    }
    Ok(RuleOutcome::Keep)
}

fn double(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    match args {
        [Value::Expr(e)] => Ok(Value::Expr(ctx.add(*e, *e)?)),
        _ => Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "e".into(),
            },
            "expected one expression",
        )),
    }
}

/// Loops until interrupted, advancing a fake clock through the run.
fn spin(ctx: &Ctx<'_>, _args: &[Value]) -> Result<Value, Error> {
    loop {
        ctx.check()?;
        if let verin_execution::Clock::Fake(clock) = ctx.run().clock() {
            clock.advance(std::time::Duration::from_millis(100));
        }
    }
}

pub const DECLARED: &[&str] = &["test.double", "test.spin"];

pub fn descriptor(
    name: &str,
    properties: FunctionProperties,
    construct: Option<ConstructRule>,
) -> FunctionDescriptor {
    FunctionDescriptor {
        name: name.into(),
        decorations: Decorations::default(),
        arity: None,
        properties,
        construct,
        facts: None,
    }
}

pub fn builder() -> RegistryBuilder {
    let mut b = RegistryBuilder::new();
    let ac = |identity| FunctionProperties {
        associative: true,
        commutativity: Commutativity::AmongScalars,
        identity: Some(Identity::Integer(identity)),
        holds_arguments: false,
        keeps_argument_guards: false,
        ..FunctionProperties::default()
    };
    b.builtin_function(BuiltinFunction::Add, descriptor("add", ac(0), None))
        .unwrap();
    b.builtin_function(
        BuiltinFunction::Multiply,
        descriptor("multiply", ac(1), Some(toy_multiply)),
    )
    .unwrap();
    b.builtin_function(
        BuiltinFunction::Power,
        descriptor("power", FunctionProperties::default(), None),
    )
    .unwrap();
    b.builtin_function(
        BuiltinFunction::NotEqual,
        descriptor("not_equal", FunctionProperties::default(), None),
    )
    .unwrap();
    b.operation("test.double", double).unwrap();
    b.operation("test.spin", spin).unwrap();
    b
}

pub fn registry() -> Arc<Registry> {
    Arc::new(builder().finish(DECLARED).unwrap())
}

pub fn workspace() -> Workspace {
    Workspace::new(registry())
}

/// Runs `body` in a fresh workspace with default settings and no limits.
pub fn with_ctx<R>(body: impl FnOnce(&Ctx<'_>) -> Result<R, Error>) -> R {
    with_registry(registry(), body)
}

/// Like `with_ctx`, with a registry the test extended.
pub fn with_registry<R>(
    registry: Arc<Registry>,
    body: impl FnOnce(&Ctx<'_>) -> Result<R, Error>,
) -> R {
    let test = verin_test_support::start();
    let ws = Workspace::new(registry);
    test.track_engine_memory(ws.engine_memory());
    let run = Run::unlimited();
    let result = ws.run(Arc::new(Settings::default()), &run, body).unwrap();
    // The workspace must return every byte before the test ends.
    drop(ws);
    test.finish();
    result
}

/// Declared operations plus the ones a test adds.
pub fn declared_with(extra: &[&'static str]) -> Vec<&'static str> {
    DECLARED.iter().chain(extra).copied().collect()
}

pub fn int(ctx: &Ctx<'_>, v: i64) -> Expr {
    ctx.integer(Integer::from_i64(v)).unwrap()
}

pub fn sym(ctx: &Ctx<'_>, name: &str) -> Expr {
    ctx.symbol(name, SymbolOptions::default()).unwrap()
}
