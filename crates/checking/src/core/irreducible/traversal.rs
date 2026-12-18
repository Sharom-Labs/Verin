//! Degree-pruned ordered-subset replay. The arithmetic adapter extends the
//! current product; this routine accounts for every admissible selection.

pub(crate) trait Recombination<P, E> {
    fn check(&self) -> Result<(), E>;
    fn degree(&self, p: &P) -> usize;
    /// `None` means the new subset was not excluded. Errors also stop replay.
    fn extend_and_exclude(&self, product: &P, part: &P) -> Result<Option<P>, E>;
}

pub(crate) fn excludes<P, E, A: Recombination<P, E>>(
    ops: &A,
    parts: &[P],
    product: &P,
    half: usize,
    start: usize,
) -> Result<bool, E> {
    let degree = ops.degree(product);
    let mut i = start;
    while i < parts.len() {
        ops.check()?;
        let part = &parts[i];
        let weight = ops.degree(part);
        if degree <= half && weight <= half - degree {
            let Some(candidate) = ops.extend_and_exclude(product, part)? else {
                return Ok(false);
            };
            if !excludes(ops, parts, &candidate, half, i + 1)? {
                return Ok(false);
            }
        }
        i += 1;
    }
    Ok(true)
}
