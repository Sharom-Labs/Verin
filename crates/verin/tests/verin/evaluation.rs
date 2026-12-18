use std::sync::Arc;
use verin::{Evaluation, ParseOptions, ParsingOperations, Run, Settings, Workspace, registry};

#[test]
fn releasing_holds_agrees_with_constructing_without_them() {
    let workspace = Workspace::new(registry());
    let run = Run::unlimited();
    workspace
        .run(Arc::new(Settings::default()), &run, |ctx| {
            for coefficient in -1..=1 {
                for power in 1..=2 {
                    let text = format!("({coefficient}*x + x)^{power}/x");
                    let options = ParseOptions {
                        hold: true,
                        ..Default::default()
                    };
                    let held = ctx.parse(&text, options)?;
                    let plain = ctx.parse(&text, Default::default())?;
                    assert_eq!(ctx.evaluate(held)?, plain, "{text}");
                    assert_eq!(ctx.evaluate(plain)?, plain, "{text}");
                }
            }
            Ok::<(), verin::Error>(())
        })
        .unwrap();
}
