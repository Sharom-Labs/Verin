//! Fast exact residual checks over integers with bounded word sizes.

use verin_execution::Run;
use verin_kernel::{Error, Integer};

pub(super) struct Columns<'a> {
    pub(super) entries: &'a [Integer],
    pub(super) width: usize,
    pub(super) left: &'a [usize],
    pub(super) right: &'a [usize],
}

/// Prove once that products and partial sums fit in i128, then use
/// allocation-free exact dot products. Larger systems use Integer dots.
impl Columns<'_> {
    pub(super) fn verify(
        &self,
        rows: impl Iterator<Item = usize>,
        numerators: &[Integer],
        determinant: &Integer,
        run: &Run,
    ) -> Result<Option<bool>, Error> {
        let count_bits = usize::BITS - self.left.len().leading_zeros();
        let input_bits = self
            .entries
            .iter()
            .map(Integer::bit_length)
            .max()
            .unwrap_or(0);
        let weight_bits = numerators
            .iter()
            .map(Integer::bit_length)
            .max()
            .unwrap_or(0);
        if input_bits + (weight_bits + u64::from(count_bits)).max(determinant.bit_length()) > 127 {
            return Ok(None);
        }
        let determinant = determinant.to_i128().expect("bounded determinant");
        let weights: Vec<_> = (0..self.right.len())
            .map(|j| {
                numerators
                    .iter()
                    .skip(j)
                    .step_by(self.right.len())
                    .map(|a| a.to_i128().expect("bounded numerator"))
                    .collect::<Vec<_>>()
            })
            .collect();
        for row in rows {
            run.check()?;
            let entries = &self.entries[row * self.width..(row + 1) * self.width];
            let left: Vec<_> = self
                .left
                .iter()
                .map(|&k| entries[k].to_i128().expect("bounded entry"))
                .collect();
            for (&column, right) in self.right.iter().zip(&weights) {
                let sum = left.iter().zip(right).map(|(&a, &b)| a * b).sum::<i128>();
                if sum != entries[column].to_i128().expect("bounded entry") * determinant {
                    return Ok(Some(false));
                }
            }
        }
        Ok(Some(true))
    }
}
