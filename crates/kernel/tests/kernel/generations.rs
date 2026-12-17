use std::sync::Arc;

use cedar_execution::{EngineMemory, Run};
use cedar_kernel::*;

use crate::support::*;

#[test]
fn handles_from_an_older_generation_are_rejected() {
    let mut ws = workspace();
    let run = Run::unlimited();
    let settings = Arc::new(Settings::default());
    let x = ws.run(settings.clone(), &run, |ctx| sym(ctx, "x"));
    ws.restart();
    let err = ws.run(settings, &run, |ctx| ctx.view(x).map(|_| ()).unwrap_err());
    assert!(matches!(err.kind, ErrorKind::StaleHandle));
}

#[test]
fn handles_from_another_workspace_are_rejected() {
    let (a, b) = (workspace(), workspace());
    let run = Run::unlimited();
    let settings = Arc::new(Settings::default());
    let x = a.run(settings.clone(), &run, |ctx| sym(ctx, "x"));
    let err = b.run(settings, &run, |ctx| ctx.view(x).map(|_| ()).unwrap_err());
    assert!(matches!(err.kind, ErrorKind::WorkspaceMismatch));
}

#[test]
fn restart_returns_every_accounted_byte() {
    let mut ws = workspace();
    let before = ws.engine_memory().current();
    let run = Run::unlimited();
    ws.run(Arc::new(Settings::default()), &run, |ctx| {
        for i in 0..100 {
            let _ = ctx.add(sym(ctx, "x"), int(ctx, i));
        }
    });
    assert!(ws.engine_memory().current() > before);
    ws.restart();
    assert_eq!(ws.engine_memory().current(), before);
}

#[test]
fn dropping_a_workspace_returns_every_accounted_byte() {
    let memory = EngineMemory::new();
    let ws = Workspace::with_engine_memory(registry(), memory.clone());
    let run = Run::unlimited();
    ws.run(Arc::new(Settings::default()), &run, |ctx| {
        let x = sym(ctx, "x");
        for i in 0..20 {
            let _ = ctx.multiply(x, int(ctx, i));
        }
    });
    assert!(memory.current() > 0);
    drop(ws);
    assert_eq!(memory.current(), 0);
}

#[test]
fn a_restarted_workspace_rebuilds_from_scratch() {
    let mut ws = workspace();
    let run = Run::unlimited();
    let settings = Arc::new(Settings::default());
    let (old, old_hash) = ws.run(settings.clone(), &run, |ctx| {
        let e = ctx.add(sym(ctx, "x"), int(ctx, 1)).unwrap();
        (e, ctx.content_hash(e))
    });
    ws.restart();
    ws.run(settings, &run, |ctx| {
        let e = ctx.add(sym(ctx, "x"), int(ctx, 1)).unwrap();
        assert_ne!(e, old);
        assert_eq!(ctx.content_hash(e), old_hash);
        assert!(matches!(
            ctx.check_handle(old).unwrap_err().kind,
            ErrorKind::StaleHandle
        ));
    });
}
