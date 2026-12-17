use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

use crate::{Interrupt, Run};

/// Applies `f` to every item and returns the results in input order.
///
/// The result never depends on the number of threads: work is split across
/// up to `run.threads()` workers, but results are placed by input position,
/// and the first interrupt by input position wins. `f` receives the item's
/// position so per-task state (such as fresh-symbol numbering) can be derived
/// from it rather than from scheduling order.
///
/// With several threads, items after an interrupted one may still be
/// started (their results are discarded); `f` must not rely on items after
/// a failing one being skipped. A panic in `f` propagates to the caller.
pub fn map_in_order<T, R, F>(run: &Run, items: &[T], f: F) -> Result<Vec<R>, Interrupt>
where
    T: Sync,
    R: Send,
    F: Fn(usize, &T) -> Result<R, Interrupt> + Sync,
{
    let workers = run.threads().min(items.len());
    if workers <= 1 {
        return map_sequentially(run, items, &f);
    }
    map_in_parallel(run, items, &f, workers)
}

/// The reference implementation: the parallel path must give identical
/// results (tested).
fn map_sequentially<T, R, F>(run: &Run, items: &[T], f: &F) -> Result<Vec<R>, Interrupt>
where
    F: Fn(usize, &T) -> Result<R, Interrupt>,
{
    let mut out = Vec::with_capacity(items.len());
    for (index, item) in items.iter().enumerate() {
        run.check()?;
        out.push(f(index, item)?);
    }
    Ok(out)
}

/// One task's position and outcome.
type Outcome<R> = (usize, Result<R, Interrupt>);

fn map_in_parallel<T, R, F>(
    run: &Run,
    items: &[T],
    f: &F,
    workers: usize,
) -> Result<Vec<R>, Interrupt>
where
    T: Sync,
    R: Send,
    F: Fn(usize, &T) -> Result<R, Interrupt> + Sync,
{
    // Workers claim small contiguous chunks in input order, so the load
    // balances while each chunk stays cache friendly.
    let chunk = (items.len() / (workers * 4)).max(1);
    let next = AtomicUsize::new(0);
    // The smallest position whose task was interrupted so far. It only
    // decreases, and a position is skipped only when it is already past it,
    // so every position before the final value is computed.
    let first_interrupt = AtomicUsize::new(usize::MAX);

    let worker = || {
        let mut outcomes: Vec<Outcome<R>> = Vec::new();
        loop {
            let start = next.fetch_add(chunk, Ordering::Relaxed);
            if start >= items.len() {
                break;
            }
            let end = (start + chunk).min(items.len());
            for (offset, item) in items[start..end].iter().enumerate() {
                let index = start + offset;
                if index > first_interrupt.load(Ordering::Relaxed) {
                    break;
                }
                let outcome = run.check().and_then(|()| f(index, item));
                if outcome.is_err() {
                    first_interrupt.fetch_min(index, Ordering::Relaxed);
                }
                outcomes.push((index, outcome));
            }
        }
        outcomes
    };

    let per_worker: Vec<Vec<Outcome<R>>> = thread::scope(|scope| {
        let handles: Vec<_> = (0..workers).map(|_| scope.spawn(worker)).collect();
        handles
            .into_iter()
            .map(|handle| match handle.join() {
                Ok(outcomes) => outcomes,
                Err(panic) => std::panic::resume_unwind(panic),
            })
            .collect()
    });

    let mut slots: Vec<Option<Result<R, Interrupt>>> = Vec::with_capacity(items.len());
    slots.resize_with(items.len(), || None);
    for outcomes in per_worker {
        for (index, outcome) in outcomes {
            slots[index] = Some(outcome);
        }
    }
    let mut out = Vec::with_capacity(items.len());
    for slot in slots {
        match slot {
            Some(Ok(value)) => out.push(value),
            Some(Err(interrupt)) => return Err(interrupt),
            None => unreachable!("a position before the first interrupt was skipped"),
        }
    }
    Ok(out)
}
