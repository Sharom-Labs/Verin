//! Integer square roots.

use cedar_execution::{Interrupt, Run};

use super::{
    add, bit_length, compare, divide, is_equal, is_less, multiply, shift_left, shift_right,
};

/// `floor(sqrt(value))` and whether the root is exact.
///
/// Newton's iteration `x <- (x + value / x) / 2` from a power of two at or
/// above the root decreases strictly until it reaches the floor of the
/// root (Brent and Zimmermann, Modern Computer Arithmetic, algorithm 1.13).
pub(crate) fn floor_square_root(value: &[u64], run: &Run) -> Result<(Vec<u64>, bool), Interrupt> {
    if value.is_empty() {
        return Ok((Vec::new(), true));
    }
    // 2^ceil(bits / 2) >= sqrt(value).
    let bits = bit_length(value);
    let mut root = shift_left(&[1], bits.div_ceil(2));
    loop {
        run.check()?;
        let (quotient, _) = divide(value, &root, Some(run))?;
        let next = shift_right(&add(&root, &quotient), 1);
        if !is_less(compare(&next, &root)) {
            break;
        }
        root = next;
    }
    let square = multiply(&root, &root, Some(run))?;
    let exact = is_equal(compare(&square, value));
    Ok((root, exact))
}
