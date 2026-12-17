use crate::{Interrupt, Run};

/// Applies `f` to every item and returns the results in input order.
///
/// The result never depends on the number of threads: work may be split
/// across `run.threads()` workers, but results are placed by input position,
/// and the first interrupt by input position wins. `f` receives the item's
/// position so per-task state (such as fresh-symbol numbering) can be derived
/// from it rather than from scheduling order.
pub fn map_in_order<T, R, F>(run: &Run, items: &[T], f: F) -> Result<Vec<R>, Interrupt>
where
    T: Sync,
    R: Send,
    F: Fn(usize, &T) -> Result<R, Interrupt> + Sync,
{
    // Single-threaded reference implementation; the parallel version must
    // give identical results (tested).
    let mut out = Vec::with_capacity(items.len());
    for (index, item) in items.iter().enumerate() {
        run.check()?;
        out.push(f(index, item)?);
    }
    Ok(out)
}
