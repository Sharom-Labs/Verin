//! Parallel maps whose results never depend on the number of threads.
//!
//! Work is split by the input alone; up to `run.threads()` threads (the
//! caller and helpers from a [`ThreadBudget`]) claim chunks of positions
//! from a shared counter, and outcomes are placed by position. The first
//! failure *by position* decides, as it would in a sequential loop.
//!
//! Helpers are scoped threads started per call: a persistent pool would
//! have to run closures that borrow the caller's stack, which safe Rust
//! allows only through `std::thread::scope` (see docs/design/parallelism.md,
//! "Pool").

mod budget;

pub use budget::ThreadBudget;

use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

use crate::{CancelToken, Interrupt, Run};

/// Applies `f` to every item and returns the results in input order.
///
/// The result never depends on the number of threads: work is split across
/// up to `run.threads()` threads, but results are placed by input position,
/// and the first error by input position wins. `f` receives the item's
/// position so per-task state (such as fresh-symbol numbering) can be derived
/// from it rather than from scheduling order.
///
/// With several threads, items after a failing one may still be started
/// (their results are discarded); `f` must not rely on items after a failing
/// one being skipped. A panic in `f` propagates to the caller. Helpers come
/// from the process's [`ThreadBudget`].
pub fn map_in_order<T, R, E, F>(run: &Run, items: &[T], f: F) -> Result<Vec<R>, E>
where
    T: Sync,
    R: Send,
    E: Send + From<Interrupt>,
    F: Fn(usize, &T) -> Result<R, E> + Sync,
{
    ThreadBudget::process().map_in_order(run, items, f)
}

/// The first item, by position, for which `f` finds something: what
/// `items.iter().enumerate()` with an early return would give, and the same
/// on any number of threads.
///
/// `f` returns `Ok(None)` to go on to the next item. An error decides
/// unless an earlier item succeeded. With several threads later items run
/// speculatively; `f` receives a [`Run`] that stops (reporting `Cancelled`)
/// once an earlier item has decided the search, and should check it like
/// any run. Their results are discarded.
pub fn first_in_order<T, R, E, F>(run: &Run, items: &[T], f: F) -> Result<Option<(usize, R)>, E>
where
    T: Sync,
    R: Send,
    E: Send + From<Interrupt>,
    F: Fn(&Run, usize, &T) -> Result<Option<R>, E> + Sync,
{
    ThreadBudget::process().first_in_order(run, items, f)
}

impl ThreadBudget {
    /// [`map_in_order`] with helpers from this budget.
    pub fn map_in_order<T, R, E, F>(&self, run: &Run, items: &[T], f: F) -> Result<Vec<R>, E>
    where
        T: Sync,
        R: Send,
        E: Send + From<Interrupt>,
        F: Fn(usize, &T) -> Result<R, E> + Sync,
    {
        let decided = AtomicUsize::new(usize::MAX);
        let task = |index: usize, item: &T| {
            let outcome = run.check().map_err(E::from).and_then(|()| f(index, item));
            if outcome.is_err() {
                decided.fetch_min(index, Ordering::Relaxed);
            }
            outcome
        };
        let outcomes = self.run_positions(run, items, &decided, &task);
        let mut out = Vec::with_capacity(items.len());
        for outcome in outcomes {
            match outcome {
                Some(Ok(value)) => out.push(value),
                Some(Err(error)) => return Err(error),
                None => unreachable!("a position before the first failure was skipped"),
            }
        }
        Ok(out)
    }

    /// [`first_in_order`] with helpers from this budget.
    pub fn first_in_order<T, R, E, F>(
        &self,
        run: &Run,
        items: &[T],
        f: F,
    ) -> Result<Option<(usize, R)>, E>
    where
        T: Sync,
        R: Send,
        E: Send + From<Interrupt>,
        F: Fn(&Run, usize, &T) -> Result<Option<R>, E> + Sync,
    {
        let decided = AtomicUsize::new(usize::MAX);
        // Tasks running speculatively, with the tokens that stop them.
        let running: Mutex<Vec<(usize, CancelToken)>> = Mutex::new(Vec::new());
        let speculative = run.threads() > 1 && items.len() > 1;
        let task = |index: usize, item: &T| {
            let outcome = if speculative {
                let (child, stop) = run.child();
                lock(&running).push((index, stop.clone()));
                // Decided after this task was claimed but before it was
                // listed: nobody stopped it, so stop it here.
                if index > decided.load(Ordering::Relaxed) {
                    stop.cancel();
                }
                let outcome = run_one(&child, index, item, &f);
                lock(&running).retain(|(other, _)| *other != index);
                outcome
            } else {
                run_one(run, index, item, &f)
            };
            if !matches!(outcome, Ok(None)) {
                decided.fetch_min(index, Ordering::Relaxed);
                for (other, stop) in lock(&running).iter() {
                    if *other > index {
                        stop.cancel();
                    }
                }
            }
            outcome
        };
        let outcomes = self.run_positions(run, items, &decided, &task);
        for (index, outcome) in outcomes.into_iter().enumerate() {
            match outcome {
                Some(Ok(None)) => {}
                Some(Ok(Some(found))) => return Ok(Some((index, found))),
                Some(Err(error)) => return Err(error),
                None => unreachable!("a position before the deciding one was skipped"),
            }
        }
        Ok(None)
    }

    /// Runs `task` on every position up to the smallest one stored in
    /// `decided` (positions past it may be skipped), on the calling thread
    /// and as many helpers as `run.threads()` asks and this budget grants.
    /// Outcomes by position; `None` for skipped positions, all of which lie
    /// past the final value of `decided`.
    fn run_positions<T, O, F>(
        &self,
        run: &Run,
        items: &[T],
        decided: &AtomicUsize,
        task: &F,
    ) -> Vec<Option<O>>
    where
        T: Sync,
        O: Send,
        F: Fn(usize, &T) -> O + Sync,
    {
        let wanted = run.threads().min(items.len()).saturating_sub(1);
        let grant = if wanted == 0 {
            None
        } else {
            Some(self.acquire(wanted))
        };
        let helpers = grant.as_ref().map_or(0, |grant| grant.count);
        let mut slots: Vec<Option<O>> = Vec::with_capacity(items.len());
        slots.resize_with(items.len(), || None);
        if helpers == 0 {
            for (index, item) in items.iter().enumerate() {
                if index > decided.load(Ordering::Relaxed) {
                    break;
                }
                slots[index] = Some(task(index, item));
            }
            return slots;
        }
        // Small contiguous chunks claimed in input order: the load balances
        // while each chunk stays cache friendly.
        let chunk = (items.len() / ((helpers + 1) * 4)).max(1);
        let next = AtomicUsize::new(0);
        let worker = || claim_chunks(items, chunk, &next, decided, task);
        let per_thread: Vec<Vec<(usize, O)>> = thread::scope(|scope| {
            let handles: Vec<_> = (0..helpers)
                .map(|_| scope.spawn(|| crate::on_engine_stack(worker)))
                .collect();
            let mut all = vec![worker()];
            for handle in handles {
                match handle.join() {
                    Ok(outcomes) => all.push(outcomes),
                    Err(panic) => std::panic::resume_unwind(panic),
                }
            }
            all
        });
        drop(grant);
        for outcomes in per_thread {
            for (index, outcome) in outcomes {
                slots[index] = Some(outcome);
            }
        }
        slots
    }
}

/// One thread's share: chunks claimed from `next` until none are left,
/// skipping positions past `decided`.
fn claim_chunks<T, O, F>(
    items: &[T],
    chunk: usize,
    next: &AtomicUsize,
    decided: &AtomicUsize,
    task: &F,
) -> Vec<(usize, O)>
where
    F: Fn(usize, &T) -> O,
{
    let mut outcomes = Vec::new();
    loop {
        let start = next.fetch_add(chunk, Ordering::Relaxed);
        if start >= items.len() {
            break;
        }
        let end = (start + chunk).min(items.len());
        claim_range(items, start, end, decided, task, &mut outcomes);
    }
    outcomes
}

fn claim_range<T, O, F>(
    items: &[T],
    start: usize,
    end: usize,
    decided: &AtomicUsize,
    task: &F,
    outcomes: &mut Vec<(usize, O)>,
) where
    F: Fn(usize, &T) -> O,
{
    for (offset, item) in items[start..end].iter().enumerate() {
        let index = start + offset;
        if index > decided.load(Ordering::Relaxed) {
            break;
        }
        outcomes.push((index, task(index, item)));
    }
}

fn run_one<T, R, E, F>(run: &Run, index: usize, item: &T, f: &F) -> Result<Option<R>, E>
where
    E: From<Interrupt>,
    F: Fn(&Run, usize, &T) -> Result<Option<R>, E>,
{
    run.check().map_err(E::from)?;
    f(run, index, item)
}

/// The list holds plain data, so a panic elsewhere cannot leave it
/// inconsistent; recover it rather than propagate the poison.
fn lock<T>(mutex: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    mutex
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}
