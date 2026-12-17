//! Sign and number-set facts as one value, closed under the implications
//! between them, with a test for contradictions.

use cedar_kernel::{FactBits, Facts, StandardDomain};

/// The part of [`Facts`] conditions can imply: standard-domain membership
/// and sign bits (plus `SCALAR`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Known {
    pub standard: u16,
    pub bits: u32,
}

const SIGNS: u32 = FactBits::POSITIVE
    | FactBits::NEGATIVE
    | FactBits::ZERO
    | FactBits::NONNEGATIVE
    | FactBits::NONPOSITIVE;
const KEPT: u32 = SIGNS | FactBits::NONZERO | FactBits::SCALAR;

const EXTENDED_COMPLEX: u16 = StandardDomain::EXTENDED_COMPLEXES;
const COMPLEX: u16 = EXTENDED_COMPLEX | StandardDomain::COMPLEXES;
const REAL: u16 = COMPLEX | StandardDomain::EXTENDED_REALS | StandardDomain::REALS;
const RATIONAL: u16 = REAL | StandardDomain::RATIONALS;
const INTEGER: u16 = RATIONAL | StandardDomain::INTEGERS;
const NATURAL: u16 = INTEGER | StandardDomain::NATURALS;

impl Known {
    pub fn of(facts: &Facts) -> Known {
        Known {
            standard: facts.domain.standard.0,
            bits: facts.bits.0 & KEPT,
        }
    }

    pub fn bits(bits: u32) -> Known {
        Known { standard: 0, bits }
    }

    pub fn join(self, other: Known) -> Known {
        Known {
            standard: self.standard | other.standard,
            bits: self.bits | other.bits,
        }
    }

    /// Whether every fact in `other` is also in `self`.
    pub fn includes(self, other: Known) -> bool {
        self.standard & other.standard == other.standard && self.bits & other.bits == other.bits
    }

    pub fn has(self, bits: u32) -> bool {
        self.bits & bits != 0
    }

    pub fn finite(self) -> bool {
        self.standard & StandardDomain::COMPLEXES != 0
    }

    pub fn real(self) -> bool {
        self.standard & StandardDomain::REALS != 0
    }

    pub fn nonnegative(self) -> bool {
        self.has(FactBits::NONNEGATIVE | FactBits::POSITIVE | FactBits::ZERO)
    }

    pub fn nonpositive(self) -> bool {
        self.has(FactBits::NONPOSITIVE | FactBits::NEGATIVE | FactBits::ZERO)
    }

    pub fn positive(self) -> bool {
        self.has(FactBits::POSITIVE)
    }

    pub fn negative(self) -> bool {
        self.has(FactBits::NEGATIVE)
    }

    pub fn zero(self) -> bool {
        self.has(FactBits::ZERO)
    }

    /// Adds everything the facts imply about each other: a natural number
    /// is a nonnegative integer, a nonzero nonnegative value is positive, a
    /// finite value with a sign is real, zero is in every number set, and
    /// so on up `ℕ ⊆ ℤ ⊆ ℚ ⊆ ℝ ⊆ ℂ`.
    pub fn closed(self) -> Known {
        let mut known = self;
        // Two rounds reach the fixed point: the second sees what the first
        // derived (for example, a natural number's sign).
        for _ in 0..2 {
            let mut bits = known.bits;
            let mut standard = known.standard;
            if bits & FactBits::POSITIVE != 0 {
                bits |= FactBits::NONZERO | FactBits::NONNEGATIVE;
            }
            if bits & FactBits::NEGATIVE != 0 {
                bits |= FactBits::NONZERO | FactBits::NONPOSITIVE;
            }
            if bits & FactBits::ZERO != 0 {
                bits |= FactBits::NONNEGATIVE | FactBits::NONPOSITIVE;
                standard |= NATURAL;
            }
            let both = FactBits::NONNEGATIVE | FactBits::NONPOSITIVE;
            if bits & both == both {
                bits |= FactBits::ZERO;
            }
            if bits & FactBits::NONZERO != 0 {
                if bits & FactBits::NONNEGATIVE != 0 {
                    bits |= FactBits::POSITIVE;
                }
                if bits & FactBits::NONPOSITIVE != 0 {
                    bits |= FactBits::NEGATIVE;
                }
            }
            if standard & StandardDomain::COMPLEXES != 0 && bits & SIGNS != 0 {
                standard |= REAL;
            }
            for (member, implied) in [
                (StandardDomain::NATURALS, NATURAL),
                (StandardDomain::INTEGERS, INTEGER),
                (StandardDomain::RATIONALS, RATIONAL),
                (StandardDomain::REALS, REAL),
                (StandardDomain::COMPLEXES, COMPLEX),
                (StandardDomain::EXTENDED_REALS, EXTENDED_COMPLEX),
            ] {
                if standard & member != 0 {
                    standard |= implied;
                }
            }
            if standard & StandardDomain::NATURALS != 0 {
                bits |= FactBits::NONNEGATIVE;
            }
            if standard & StandardDomain::INTEGERS != 0 && bits & FactBits::NONNEGATIVE != 0 {
                standard |= NATURAL;
            }
            known = Known { standard, bits };
        }
        known
    }

    /// Whether no value can have all these facts. Call on closed facts.
    pub fn contradictory(self) -> bool {
        let both = |a: u32, b: u32| self.bits & a != 0 && self.bits & b != 0;
        both(FactBits::POSITIVE, FactBits::NONPOSITIVE)
            || both(FactBits::NEGATIVE, FactBits::NONNEGATIVE)
            || both(FactBits::ZERO, FactBits::NONZERO)
    }

    /// As kernel facts, for [`cedar_kernel::Ctx::with_assumed_facts`].
    pub fn to_facts(self) -> Facts {
        let mut facts = Facts::default();
        facts.domain.standard = StandardDomain(self.standard);
        facts.bits = FactBits(self.bits);
        facts
    }
}
