//! Tuned wide integer products for the runtime series.

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::fixed::Result;

pub(super) fn multiply(a: &Integer, b: &Integer, run: &Run) -> Result<Integer> {
    Ok(a.multiply_wide(b, run)?)
}
