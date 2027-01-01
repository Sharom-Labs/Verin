//! Counted work: a measure of cost that is the same on every machine and
//! on every run, for a computation that takes turns with another one.
//!
//! One unit is about one multiplication and addition of residues of half a
//! word in a sparse row, near a nanosecond. The weights of other operations
//! are estimates in this unit; they decide which algorithm gets how much
//! time, never what the result is.

use std::cell::Cell;

use verin_arithmetic::Rational;

/// The work a computation has done, and how much it may do before it has to
/// pause.
pub(crate) struct Meter {
    used: Cell<u64>,
    limit: Cell<u64>,
}

impl Meter {
    pub fn unlimited() -> Meter {
        Meter::with_limit(u64::MAX)
    }

    pub fn with_limit(limit: u64) -> Meter {
        Meter {
            used: Cell::new(0),
            limit: Cell::new(limit),
        }
    }

    pub fn used(&self) -> u64 {
        self.used.get()
    }

    /// Let the computation go on until it has used `limit` in all.
    pub fn allow(&self, limit: u64) {
        self.limit.set(limit);
    }

    #[inline]
    pub fn charge(&self, units: u64) {
        self.used.set(self.used.get().saturating_add(units));
    }

    #[inline]
    pub fn is_exhausted(&self) -> bool {
        self.used.get() >= self.limit.get()
    }
}

/// The work of one cancellation in the sparse reducer: a merge of rows with
/// `terms` terms in all. The coefficients of each row are multiplied by the
/// leading coefficient of the other, and are taken to be about as long as
/// their own: the two rows were reduced with the same basis.
///
/// The price of a product grows with both lengths. An earlier implementation
/// that counted terms alone gave Buchberger's algorithm a fifth of its share
/// once its coefficients had thousands of bits.
#[inline]
pub(crate) fn of_cancellation(terms: usize, left_bits: u64, right_bits: u64) -> u64 {
    let left = left_bits / u64::from(u64::BITS);
    let right = right_bits / u64::from(u64::BITS);
    (terms as u64).saturating_mul(16 + 4 * (left + right) + of_product(left, right))
}

/// The work to remove the common factor of `terms` coefficients of about
/// `bits` bits: a division each, and the Euclidean algorithm for the first
/// few. After those the common factor is known or short.
#[inline]
pub(crate) fn of_content(terms: usize, bits: u64) -> u64 {
    let words = bits / u64::from(u64::BITS);
    (terms as u64)
        .saturating_mul(8 + 2 * words)
        .saturating_add(4 * of_product(words, words).saturating_add(words))
}

/// The work to add a product with `factor` to a fraction: several common
/// divisors, which cost the square of the length.
#[inline]
pub(crate) fn of_rational_product(factor: &Rational) -> u64 {
    let bits = factor.numerator().bit_length() + factor.denominator().bit_length();
    let words = bits / u64::from(u64::BITS);
    32 + bits + 4 * of_product(words, words)
}

/// The word products in a product of numbers of so many words. Beyond
/// [`SCHOOL`] words in the shorter one the multiplication is a faster one.
#[inline]
fn of_product(left: u64, right: u64) -> u64 {
    left.max(right).saturating_mul(left.min(right).min(SCHOOL))
}

/// From this length on a product costs about as if its shorter factor did
/// not grow any more.
const SCHOOL: u64 = 64;
