//! Fast exact residual checks over integers, with word-sized matrix entries.

use verin_execution::Run;
use verin_kernel::{Error, Integer};

pub(super) struct Columns<'a> {
    pub(super) entries: &'a [Integer],
    pub(super) width: usize,
    pub(super) left: &'a [usize],
    pub(super) right: &'a [usize],
}

/// Prove once that products and partial sums fit in i128, then use
/// allocation-free exact dot products. For wide weights use signed digit
/// planes; if the entries themselves are too wide, ask for Integer dots.
impl Columns<'_> {
    pub(super) fn verify(
        &self,
        rows: impl Iterator<Item = usize>,
        numerators: &[Integer],
        determinant: &Integer,
        run: &Run,
    ) -> Result<Option<bool>, Error> {
        if self.right.is_empty() {
            return Ok(Some(true));
        }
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
            return self.verify_word_entries(
                rows,
                numerators,
                determinant,
                input_bits,
                weight_bits,
                run,
            );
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

    /// The matrix is still small even when its computed coordinates are not.
    /// Break each weight into signed digits; dot products use native words,
    /// with a carry only between complete digit planes, not every product.
    fn verify_word_entries(
        &self,
        rows: impl Iterator<Item = usize>,
        numerators: &[Integer],
        determinant: &Integer,
        input_bits: u64,
        weight_bits: u64,
        run: &Run,
    ) -> Result<Option<bool>, Error> {
        let count_bits = u64::from(usize::BITS - (self.left.len() + 1).leading_zeros());
        // Bound the sum of all digit products by 2^62. The carry from a
        // preceding digit is at most that bound divided by (radix - 1).
        let digit_bits = 62u64.saturating_sub(input_bits + count_bits).min(32);
        if digit_bits < 8 {
            return Ok(None);
        }
        let Some(entries) = self
            .entries
            .iter()
            .map(Integer::to_i64)
            .collect::<Option<Vec<_>>>()
        else {
            return Ok(None);
        };
        let digits = weight_bits
            .max(determinant.bit_length())
            .div_ceil(digit_bits) as usize;
        let mask = (1 << digit_bits) - 1;
        let width = self.right.len();
        let stride = self.left.len() + 1;
        let Some(plane_len) = digits
            .checked_mul(stride)
            .and_then(|n| n.checked_mul(width))
        else {
            return Ok(None);
        };
        if plane_len == 0 {
            return Ok(Some(true));
        }
        let mut planes = vec![0; plane_len];
        for (j, column) in planes.chunks_exact_mut(digits * stride).enumerate() {
            run.check()?;
            let weights = numerators
                .iter()
                .skip(j)
                .step_by(width)
                .map(|w| (w, w.is_negative()))
                .chain(std::iter::once((determinant, !determinant.is_negative())));
            for (i, (weight, negative)) in weights.enumerate() {
                let words = weight.magnitude_limbs();
                for (k, plane) in column.chunks_exact_mut(stride).enumerate() {
                    let bit = k * digit_bits as usize;
                    let offset = bit % 64;
                    let low = words.get(bit / 64).copied().unwrap_or(0) >> offset;
                    let high = if offset + digit_bits as usize > 64 {
                        words.get(bit / 64 + 1).copied().unwrap_or(0) << (64 - offset)
                    } else {
                        0
                    };
                    let digit = ((low | high) & mask) as i64;
                    plane[i] = if negative { -digit } else { digit };
                }
            }
        }
        let mut left = vec![0i64; stride];
        for row in rows {
            run.check()?;
            let data = &entries[row * self.width..(row + 1) * self.width];
            for (slot, &i) in left.iter_mut().zip(self.left) {
                *slot = data[i];
            }
            for (&j, column) in self.right.iter().zip(planes.chunks_exact(digits * stride)) {
                left[stride - 1] = data[j];
                let mut carry = 0i64;
                for plane in column.chunks_exact(stride) {
                    let sum = carry + left.iter().zip(plane).map(|(&x, &d)| x * d).sum::<i64>();
                    if (sum as u64) & mask != 0 {
                        return Ok(Some(false));
                    }
                    carry = sum >> digit_bits;
                }
                if carry != 0 {
                    return Ok(Some(false));
                }
            }
        }
        Ok(Some(true))
    }
}
