//! Counted work: a measure of cost that is the same on every machine and
//! on every run, for a computation that takes turns with another one.
//!
//! One unit is about one multiplication and addition of residues of half a
//! word in a sparse row, near a nanosecond. The weights of other operations
//! are estimates in this unit; they decide which algorithm gets how much
//! time, never what the result is.

use std::cell::Cell;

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
/// `terms` terms in all, whose coefficients are multiplied by factors of
/// `factor_bits` bits in all.
#[inline]
pub(crate) fn of_cancellation(terms: usize, factor_bits: u64) -> u64 {
    let words = factor_bits / u64::from(u64::BITS);
    (terms as u64).saturating_mul(16 + 4 * words)
}
