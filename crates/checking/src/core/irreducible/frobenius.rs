//! Replay the binary powers and the degree tests of the Frobenius criterion.

pub(crate) trait Frobenius<P, E> {
    /// Return a representative only if the reduction identity was checked.
    fn product(&self, left: &P, right: &P) -> Result<Option<P>, E>;
    fn coprime_difference(&self, power: &P, variable: &P) -> Result<bool, E>;
}

#[allow(clippy::manual_is_multiple_of)] // Extract the parity test as a scalar remainder.
fn power<P: Clone, E, A: Frobenius<P, E>>(
    ops: &A,
    mut acc: P,
    mut base: P,
    mut exponent: u64,
) -> Result<Option<P>, E> {
    while exponent > 0 {
        if exponent % 2 != 0 {
            let Some(next) = ops.product(&acc, &base)? else {
                return Ok(None);
            };
            acc = next;
        }
        exponent /= 2;
        if exponent > 0 {
            let Some(square) = ops.product(&base, &base)? else {
                return Ok(None);
            };
            base = square;
        }
    }
    Ok(Some(acc))
}

pub(crate) fn accepts<P: Clone, E, A: Frobenius<P, E>>(
    ops: &A,
    one: &P,
    variable: &P,
    characteristic: u64,
    mut tests: usize,
) -> Result<bool, E> {
    let mut current = variable.clone();
    while tests > 0 {
        let Some(next) = power(ops, one.clone(), current, characteristic)? else {
            return Ok(false);
        };
        if !ops.coprime_difference(&next, variable)? {
            return Ok(false);
        }
        current = next;
        tests -= 1;
    }
    Ok(true)
}
