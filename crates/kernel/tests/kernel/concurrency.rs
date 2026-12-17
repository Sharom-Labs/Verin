use std::sync::Arc;
use std::thread;

use cedar_execution::Run;
use cedar_kernel::*;

use crate::support::*;

/// A small build: `(y + x_(i mod 5) * i) + (i mod 3)`.
fn item(ctx: &Ctx<'_>, i: i64) -> Result<Expr, Error> {
    let x = sym(ctx, &format!("x{}", i % 5));
    let y = sym(ctx, "y");
    let product = ctx.multiply(x, int(ctx, i))?;
    ctx.add(ctx.add(y, product)?, int(ctx, i % 3))
}

/// Builds items `0..count` in order on the current thread.
fn build_here(ws: &Workspace, count: i64) -> Vec<(Expr, u128)> {
    let run = Run::unlimited();
    ws.run(Arc::new(Settings::default()), &run, |ctx| {
        (0..count)
            .map(|i| {
                let e = item(ctx, i).unwrap();
                (e, ctx.content_hash(e))
            })
            .collect()
    })
}

/// Builds items `0..count` on `threads` threads (item `i` on thread
/// `i % threads`) and returns each item's handle and content hash.
fn build_on(ws: &Workspace, threads: usize, count: i64) -> Vec<(Expr, u128)> {
    let settings = Arc::new(Settings::default());
    let mut results = vec![None; count as usize];
    thread::scope(|scope| {
        let workers: Vec<_> = (0..threads)
            .map(|t| {
                let settings = settings.clone();
                scope.spawn(move || {
                    let run = Run::unlimited();
                    ws.run(settings, &run, |ctx| {
                        (t as i64..count)
                            .step_by(threads)
                            .map(|i| {
                                let e = item(ctx, i).unwrap();
                                (i, e, ctx.content_hash(e))
                            })
                            .collect::<Vec<_>>()
                    })
                })
            })
            .collect();
        for worker in workers {
            for (i, e, hash) in worker.join().unwrap() {
                results[i as usize] = Some((e, hash));
            }
        }
    });
    results.into_iter().map(Option::unwrap).collect()
}

#[test]
#[ignore = "slow: starts threads"]
fn concurrent_interning_gives_one_handle_and_one_hash() {
    let ws = workspace();
    let settings = Arc::new(Settings::default());
    let per_thread: Vec<Vec<(Expr, u128)>> = thread::scope(|scope| {
        let workers: Vec<_> = (0..8)
            .map(|t| {
                let (ws, settings) = (&ws, settings.clone());
                scope.spawn(move || {
                    let run = Run::unlimited();
                    ws.run(settings, &run, |ctx| {
                        // Each thread starts at a different item, so creation
                        // order differs between threads.
                        let mut built: Vec<(i64, Expr, u128)> = (0..16)
                            .map(|k| {
                                let i = (k + 3 * t) % 16;
                                let e = item(ctx, i).unwrap();
                                (i, e, ctx.content_hash(e))
                            })
                            .collect();
                        built.sort_by_key(|(i, _, _)| *i);
                        built.into_iter().map(|(_, e, hash)| (e, hash)).collect()
                    })
                })
            })
            .collect();
        workers.into_iter().map(|w| w.join().unwrap()).collect()
    });
    for other in &per_thread[1..] {
        assert_eq!(other, &per_thread[0]);
    }
}

#[test]
#[ignore = "slow: starts threads"]
fn results_are_identical_on_one_or_sixteen_threads() {
    let one = build_here(&workspace(), 32);
    let ws = workspace();
    let sixteen = build_on(&ws, 16, 32);
    let hashes = |results: &[(Expr, u128)]| results.iter().map(|r| r.1).collect::<Vec<_>>();
    assert_eq!(hashes(&one), hashes(&sixteen));
    // Rebuilding sequentially in the same workspace finds the same nodes.
    assert_eq!(build_here(&ws, 32), sixteen);
}

/// Worker threads of a parallel map read their caller's context: a `&Ctx`
/// crosses threads, and a context can be moved to the thread that uses it.
#[test]
fn contexts_can_be_shared_with_workers() {
    fn shareable<T: Send + Sync>() {}
    shareable::<Ctx<'static>>();
    shareable::<Workspace>();
    shareable::<Run>();
}
