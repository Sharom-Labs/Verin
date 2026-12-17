use std::sync::Arc;

use cedar_execution::Run;
use cedar_kernel::*;

use crate::support::*;

/// Builds x + y + 2 after creating `noise` unrelated nodes first.
fn build(ws: &Workspace, noise: i64) -> (u128, Expr) {
    let run = Run::unlimited();
    ws.run(Arc::new(Settings::default()), &run, |ctx| {
        for i in 0..noise {
            let _ = int(ctx, 1000 + i);
        }
        let e = ctx.add(ctx.add(sym(ctx, "y"), int(ctx, 2))?, sym(ctx, "x"))?;
        Ok::<_, Error>((ctx.content_hash(e), e))
    })
    .unwrap()
}

#[test]
#[ignore = "kernel not implemented yet"]
fn content_hash_ignores_creation_order_and_workspace() {
    let (h1, _) = build(&workspace(), 0);
    let (h2, _) = build(&workspace(), 50);
    assert_eq!(h1, h2);
}

#[test]
#[ignore = "kernel not implemented yet"]
fn canonical_order_ignores_creation_order() {
    with_ctx(|ctx| {
        let (b, a) = (sym(ctx, "b"), sym(ctx, "a"));
        assert_eq!(ctx.compare(a, b), ctx.compare(a, b));
        assert_eq!(ctx.compare(a, b), ctx.compare(b, a).reverse());
        Ok(())
    });
}

#[test]
#[ignore = "kernel not implemented yet"]
fn settings_keys_exclude_limits_and_threads() {
    let a = Settings::default();
    let b = Settings { threads: 8, time_limit: Some(std::time::Duration::from_secs(1)), recording: true, ..Settings::default() };
    assert_eq!(a.result_key(), b.result_key());
}
