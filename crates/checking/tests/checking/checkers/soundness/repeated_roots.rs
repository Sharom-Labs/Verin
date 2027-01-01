//! The index of a root is read from an isolation of all roots, which ends
//! only when no root is repeated. The `root` function makes its polynomial
//! irreducible; the checker does not rely on it.

use std::sync::Arc;

use verin_execution::Run;
use verin_kernel::*;

use super::checked;
use crate::support::int;

/// Algebra whose `root` keeps the polynomial it is given.
fn registry() -> Arc<Registry> {
    let mut builder = RegistryBuilder::new();
    verin_core_functions::register(&mut builder).unwrap();
    builder
        .function(FunctionDescriptor {
            name: "root".into(),
            decorations: Decorations::default(),
            arity: Some(2),
            properties: FunctionProperties::default(),
            construct: None,
            facts: None,
        })
        .unwrap();
    builder
        .operation("to_root", |_, _| Ok(Value::Nothing))
        .unwrap();
    verin_checking::register(&mut builder).unwrap();
    Arc::new(builder.finish(&["to_root"]).unwrap())
}

#[test]
fn an_index_among_repeated_roots_is_not_read() {
    let test = verin_test_support::start();
    let workspace = Workspace::new(registry());
    test.track_engine_memory(workspace.engine_memory());
    let level = workspace
        .run(Arc::new(Settings::default()), &Run::unlimited(), |ctx| {
            // (t^2 - 2)^2, with each of -√2 and √2 twice.
            let t = ctx.slot(0)?;
            let body = ctx.add(
                ctx.add(
                    ctx.power(t, int(ctx, 4))?,
                    ctx.multiply(int(ctx, -4), ctx.power(t, int(ctx, 2))?)?,
                )?,
                int(ctx, 4),
            )?;
            let root = ctx.construct(
                ctx.registry().function("root").unwrap(),
                &[ctx.lambda(1, body)?, int(ctx, 0)],
            )?;
            let value = ctx.power(int(ctx, 2), crate::support::fraction(ctx, 1, 2))?;
            checked(ctx, "to_root", &[Value::Expr(value)], Value::Expr(root))
        })
        .unwrap();
    assert_eq!(level, EvidenceLevel::Inconclusive);
    drop(workspace);
    test.finish();
}
