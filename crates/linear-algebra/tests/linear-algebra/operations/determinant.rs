use crate::engine::*;

use crate::support::*;

#[test]
fn determinants_are_deferred_in_rust_and_forced_by_observation() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2], &[3, 4]]);
        let pending = ctx.determinant(a, DeterminantOptions::default())?;
        assert_eq!(ctx.node_kind(pending)?, NodeKind::Pending);
        assert_eq!(text(ctx, ctx.force(pending)?), "-2");
        Ok(())
    });
}

#[test]
fn numeric_and_symbolic_determinants() {
    with_ctx(|ctx| {
        let a = matrix(ctx, &[&["1/2", "1/3"], &["1/4", "1/5"]]);
        assert_eq!(text(ctx, determinant(ctx, a)?), "1/60");
        let s = matrix(ctx, &[&["a", "b"], &["c", "d"]]);
        assert_eq!(text(ctx, determinant(ctx, s)?), "-b·c + a·d");
        let complex = matrix(ctx, &[&["1/2 + I", "2"], &["3", "4*I"]]);
        assert_eq!(text(ctx, determinant(ctx, complex)?), "2·ⅈ - 10");
        Ok(())
    });
}

#[test]
fn non_square_matrices_have_no_determinant() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2]]);
        assert_eq!(
            kind(determinant(ctx, a).unwrap_err()),
            ErrorKind::ShapeMismatch
        );
        Ok(())
    });
}

/// What a determinant call gives on `threads` threads in a fresh workspace,
/// with recording on: the result's text and content hash, and each recorded
/// step's kind and output hash.
fn determinant_on_threads(rows: &[Vec<i64>], threads: usize) -> (String, u128, Vec<(bool, u128)>) {
    use std::sync::Arc;
    let workspace = Workspace::new(registry());
    let run = Run::new(
        Limits::default(),
        Clock::system(),
        CancelToken::new(),
        workspace.engine_memory().clone(),
        threads,
    );
    let settings = Arc::new(Settings {
        threads,
        recording: true,
        ..Settings::default()
    });
    let recording = Arc::new(verin_checking::Recording::new());
    workspace.run(settings, &run, |ctx| {
        let rows: Vec<&[i64]> = rows.iter().map(Vec::as_slice).collect();
        let m = integers(ctx, &rows);
        let result = ctx
            .with_recorder(recording.clone(), |ctx| determinant(ctx, m))
            .unwrap();
        let steps = recording
            .steps()
            .into_iter()
            .map(|step| match step {
                verin_checking::RecordedStep::Operation(step) => match step.output {
                    Value::Expr(e) => (true, ctx.content_hash(e)),
                    _ => (true, 0),
                },
                verin_checking::RecordedStep::Construction(step) => {
                    (false, ctx.content_hash(step.output))
                }
            })
            .collect();
        (text(ctx, result), ctx.content_hash(result), steps)
    })
}

#[test]
#[ignore = "slow: a 40 × 40 determinant on 1, 2, and 4 threads"]
fn large_determinants_are_identical_on_any_number_of_threads() {
    // Large enough for the multi-modular method and its parallel path.
    let mut state = 0x5eed_0201u64;
    let rows: Vec<Vec<i64>> = (0..40)
        .map(|_| {
            (0..40)
                .map(|_| {
                    state ^= state << 13;
                    state ^= state >> 7;
                    state ^= state << 17;
                    (state % 19) as i64 - 9
                })
                .collect()
        })
        .collect();
    let one = determinant_on_threads(&rows, 1);
    assert!(one.0.len() > 30, "a large determinant: {}", one.0);
    assert!(!one.2.is_empty(), "the call was recorded");
    for threads in [2, 4] {
        assert_eq!(
            determinant_on_threads(&rows, threads),
            one,
            "{threads} threads"
        );
    }
}

/// Worker threads of a parallel map read their caller's context: a `&Ctx`
/// crosses threads, and a context can be moved to the thread that uses it.
/// (A kernel contract, kept here until the kernel's worker contexts land.)
#[test]
fn contexts_can_be_shared_with_workers() {
    let _test = verin_test_support::start();
    fn shareable<T: Send + Sync>() {}
    shareable::<Ctx<'static>>();
    shareable::<Workspace>();
    shareable::<Run>();
}
