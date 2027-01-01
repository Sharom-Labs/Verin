//! Evaluation and differentiation.

use verin_arithmetic::Integer;
use verin_execution::{Interrupt, Run};

use super::IntegerPolynomial;

/// Coefficients that Horner's rule combines directly, a power of two (to
/// be measured).
const HORNER_BLOCK: usize = 32;

impl IntegerPolynomial {
    /// The value at `point`: Horner's rule in blocks, combined in pairs
    /// with the repeated squares of the point's power, so that long
    /// polynomials need a few products of wide integers instead of many
    /// products of a wide and a narrow one.
    pub fn evaluate(&self, point: &Integer, run: &Run) -> Result<Integer, Interrupt> {
        // At zero and plus or minus one nothing grows.
        if point.bit_length() <= 1 || self.coefficients.len() <= 2 * HORNER_BLOCK {
            return horner(&self.coefficients, point, run);
        }
        let mut values = Vec::with_capacity(self.coefficients.len().div_ceil(HORNER_BLOCK));
        for block in self.coefficients.chunks(HORNER_BLOCK) {
            values.push(horner(block, point, run)?);
        }
        let mut power = point.clone();
        for _ in 0..HORNER_BLOCK.ilog2() {
            power = power.multiply(&power, run)?;
        }
        loop {
            let mut combined = Vec::with_capacity(values.len().div_ceil(2));
            for pair in values.chunks(2) {
                run.check()?;
                combined.push(match pair {
                    [low, high] => high.multiply(&power, run)?.add(low),
                    _ => pair[0].clone(),
                });
            }
            values = combined;
            if values.len() == 1 {
                return Ok(values.swap_remove(0));
            }
            power = power.multiply(&power, run)?;
        }
    }

    /// The derivative with respect to the variable.
    pub fn derivative(&self, run: &Run) -> Result<IntegerPolynomial, Interrupt> {
        if self.coefficients.len() <= 1 {
            return Ok(IntegerPolynomial::zero());
        }
        let mut result = Vec::with_capacity(self.coefficients.len() - 1);
        let mut index = 1;
        while index < self.coefficients.len() {
            let power = Integer::from_u64(index as u64);
            result.push(self.coefficients[index].multiply(&power, run)?);
            index += 1;
        }
        Ok(IntegerPolynomial::from_normalized(result))
    }
}

fn horner(coefficients: &[Integer], point: &Integer, run: &Run) -> Result<Integer, Interrupt> {
    let mut value = Integer::ZERO;
    let mut index = coefficients.len();
    while index > 0 {
        index -= 1;
        run.check()?;
        value = value.multiply(point, run)?.add(&coefficients[index]);
    }
    Ok(value)
}
