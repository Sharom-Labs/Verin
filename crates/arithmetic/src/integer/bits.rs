//! Binary shifts, single bits, and square roots, for the dyadic layer.

use cedar_execution::{Interrupt, Run};

use super::Integer;
use crate::magnitude;

impl Integer {
    /// `self * 2^bits`.
    pub(crate) fn shift_left(&self, bits: u64) -> Integer {
        if bits == 0 || self.is_zero() {
            return self.clone();
        }
        Integer::from_sign_magnitude(
            self.is_negative(),
            magnitude::shift_left(self.words(&mut [0]), bits),
        )
    }

    /// `self / 2^bits` rounded toward zero.
    pub(crate) fn shift_right_toward_zero(&self, bits: u64) -> Integer {
        if bits == 0 {
            return self.clone();
        }
        Integer::from_sign_magnitude(
            self.is_negative(),
            magnitude::shift_right(self.words(&mut [0]), bits),
        )
    }

    /// Truncate toward zero when at most 63 magnitude bits remain.
    pub(crate) fn shift_right_small(&self, bits: u64) -> Integer {
        let word = magnitude::shifted_word(self.words(&mut [0]), bits) as i64;
        if self.is_negative() {
            Integer::small(-word)
        } else {
            Integer::small(word)
        }
    }

    /// Number of trailing zero bits; 0 for zero.
    pub(crate) fn trailing_zero_bits(&self) -> u64 {
        magnitude::trailing_zeros(self.words(&mut [0]))
    }

    /// Bit `position` of the magnitude.
    pub(crate) fn magnitude_bit(&self, position: u64) -> bool {
        magnitude::bit(self.words(&mut [0]), position)
    }

    /// Whether any bit of the magnitude below `position` is set.
    pub(crate) fn magnitude_has_bits_below(&self, position: u64) -> bool {
        magnitude::any_bit_below(self.words(&mut [0]), position)
    }

    pub(crate) fn is_odd(&self) -> bool {
        self.magnitude_bit(0)
    }

    /// `floor(sqrt(|self|))` and whether it is exact.
    pub(crate) fn floor_square_root(&self, run: &Run) -> Result<(Integer, bool), Interrupt> {
        let (root, exact) = magnitude::floor_square_root(self.words(&mut [0]), run)?;
        Ok((Integer::from_sign_magnitude(false, root), exact))
    }
}
