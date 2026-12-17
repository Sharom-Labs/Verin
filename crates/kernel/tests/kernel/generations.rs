use std::sync::Arc;

use cedar_execution::Run;
use cedar_kernel::*;

use crate::support::*;

#[test]
#[ignore = "kernel not implemented yet"]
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
#[ignore = "kernel not implemented yet"]
fn handles_from_another_workspace_are_rejected() {
    let (a, b) = (workspace(), workspace());
    let run = Run::unlimited();
    let settings = Arc::new(Settings::default());
    let x = a.run(settings.clone(), &run, |ctx| sym(ctx, "x"));
    let err = b.run(settings, &run, |ctx| ctx.view(x).map(|_| ()).unwrap_err());
    assert!(matches!(err.kind, ErrorKind::WorkspaceMismatch));
}

#[test]
#[ignore = "kernel not implemented yet"]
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
