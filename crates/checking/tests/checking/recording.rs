use std::sync::Arc;

use cedar_checking::{RecordedStep, Recording, record};
use cedar_kernel::*;

use crate::support::*;

fn constructions(steps: &[RecordedStep]) -> Vec<ConstructionStep> {
    steps
        .iter()
        .filter_map(|step| match step {
            RecordedStep::Construction(step) => Some(step.clone()),
            RecordedStep::Operation(_) => None,
        })
        .collect()
}

#[test]
fn construction_rules_are_recorded_with_the_theorems_they_cite() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let one = int(ctx, 1);
        let (result, recording) = record(ctx, |ctx| ctx.power(x, one));
        assert_eq!(result?, x);
        let steps = constructions(&recording.steps());
        assert_eq!(steps.len(), 1);
        assert_eq!(steps[0].function, BuiltinFunction::Power.id());
        assert_eq!(steps[0].arguments, vec![x, one]);
        assert_eq!(steps[0].output, x);
        assert_eq!(steps[0].theorems, vec![theorem("Cedar.Rules.exponentOne")]);
        Ok(())
    });
}

#[test]
fn nothing_is_recorded_while_recording_is_off() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let recording = Arc::new(Recording::new());
        ctx.with_recorder(recording.clone(), |ctx| ctx.power(x, int(ctx, 1)))?;
        assert!(recording.is_empty());
        Ok(())
    });
}

#[test]
fn rules_that_keep_their_input_record_nothing() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let (_, recording) = record(ctx, |ctx| ctx.add(x, y));
        assert!(recording.is_empty());
        Ok(())
    });
}

#[test]
fn operation_calls_are_recorded_after_their_inner_steps() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let (result, recording) = record(ctx, |ctx| simplify(ctx, x));
        let steps = recording.take();
        let [RecordedStep::Operation(call)] = steps.as_slice() else {
            panic!("expected one operation step, got {steps:?}")
        };
        assert_eq!(call.operation, ctx.operation("simplify").unwrap());
        assert_eq!(call.output, Value::Expr(result?));
        assert!(recording.is_empty());
        Ok(())
    });
}

#[test]
fn a_trace_holds_only_the_steps_that_built_the_result() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let (results, recording) = record(ctx, |ctx| -> Result<_, Error> {
            let square = ctx.multiply(x, x)?;
            let unrelated = ctx.power(y, int(ctx, 1))?;
            Ok((ctx.add(square, int(ctx, 1))?, unrelated))
        });
        let (sum, _) = results?;
        let trace = constructions(&recording.trace(ctx, sum)?);
        // x * x → x^(1 + 1), and 1 + 1 → 2 inside it; not y^1 → y.
        assert_eq!(
            cited(&trace),
            vec!["Cedar.Rules.rationalAdd", "Cedar.Rules.squareFactor"]
        );
        assert_eq!(recording.len(), 3);
        Ok(())
    });
}

#[test]
fn several_threads_record_into_one_recording() {
    let test = cedar_test_support::start();
    let workspace = Workspace::new(registry());
    test.track_engine_memory(workspace.engine_memory());
    let recording = Arc::new(Recording::new());
    let settings = Arc::new(Settings {
        recording: true,
        ..Settings::default()
    });
    std::thread::scope(|scope| {
        for name in ["x", "y"] {
            let (workspace, recording, settings) =
                (&workspace, recording.clone(), settings.clone());
            scope.spawn(move || {
                let run = cedar_execution::Run::unlimited();
                workspace.run(settings, &run, |ctx| {
                    ctx.with_recorder(recording, |ctx| {
                        let s = symbol(ctx, name);
                        ctx.multiply(s, s).unwrap()
                    })
                });
            });
        }
    });
    // Per thread: x * x → x^(1 + 1), and 1 + 1 → 2.
    assert_eq!(recording.len(), 4);
    drop(workspace);
    test.finish();
}
