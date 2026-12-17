//! Results are identical on any number of threads.

use std::sync::Arc;
use std::thread;

use cedar_execution::Run;
use cedar_kernel::*;

use crate::support::*;

const ITEMS: i64 = 32;

/// Item `i`: declared and assumed facts on symbols shared between items.
fn item(ctx: &Ctx<'_>, i: i64) -> Result<Expr, Error> {
    let name = format!("x{}", i % 4);
    let x = if i % 3 == 0 {
        member(ctx, &format!("p{}", i % 4), "PositiveReals")
    } else {
        symbol(ctx, &name)
    };
    let e = ctx.add(
        root_of_square(ctx, x)?,
        ctx.multiply(quotient(ctx, x)?, int(ctx, i))?,
    )?;
    let function = if i % 2 == 0 {
        BuiltinFunction::Greater
    } else {
        BuiltinFunction::GreaterOrEqual
    };
    assume(ctx, e, relation(ctx, function, x, int(ctx, i % 5)))
}

fn hashes(workspace: &Workspace, threads: usize) -> Vec<u128> {
    let settings = Arc::new(Settings::default());
    let mut results = vec![0; ITEMS as usize];
    thread::scope(|scope| {
        let workers: Vec<_> = (0..threads)
            .map(|worker| {
                let settings = settings.clone();
                scope.spawn(move || {
                    let run = Run::unlimited();
                    workspace.run(settings, &run, |ctx| {
                        (worker as i64..ITEMS)
                            .step_by(threads)
                            .map(|i| (i, ctx.content_hash(item(ctx, i).unwrap())))
                            .collect::<Vec<_>>()
                    })
                })
            })
            .collect();
        for worker in workers {
            for (i, hash) in worker.join().unwrap() {
                results[i as usize] = hash;
            }
        }
    });
    results
}

#[test]
#[ignore = "slow: spawns 17 threads"]
fn one_and_sixteen_threads_agree() {
    let test = cedar_test_support::start();
    let one = Workspace::new(registry());
    let sixteen = Workspace::new(registry());
    test.track_engine_memory(one.engine_memory());
    test.track_engine_memory(sixteen.engine_memory());
    assert_eq!(hashes(&one, 1), hashes(&sixteen, 16));
    drop((one, sixteen));
    test.finish();
}
