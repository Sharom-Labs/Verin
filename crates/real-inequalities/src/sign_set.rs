//! Sets of signs: the relations `<`, `<=`, `=`, `!=`, `>=`, and `>` to zero.

/// A subset of {negative, zero, positive}. The relation `p < 0` is "the sign
/// of `p` lies in {negative}", and so on, so that conjunction, disjunction,
/// and negation of relations of one polynomial are set operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SignSet(u8);

impl SignSet {
    pub const NONE: SignSet = SignSet(0);
    /// `p < 0`.
    pub const NEGATIVE: SignSet = SignSet(1);
    /// `p = 0`.
    pub const ZERO: SignSet = SignSet(2);
    /// `p <= 0`.
    pub const NONPOSITIVE: SignSet = SignSet(3);
    /// `p > 0`.
    pub const POSITIVE: SignSet = SignSet(4);
    /// `p != 0`.
    pub const NONZERO: SignSet = SignSet(5);
    /// `p >= 0`.
    pub const NONNEGATIVE: SignSet = SignSet(6);
    pub const ALL: SignSet = SignSet(7);

    /// The set holding the sign of `value` alone.
    pub fn of(value: i32) -> SignSet {
        match value {
            0 => SignSet::ZERO,
            v if v < 0 => SignSet::NEGATIVE,
            _ => SignSet::POSITIVE,
        }
    }

    pub fn contains(self, sign: i32) -> bool {
        self.0 & SignSet::of(sign).0 != 0
    }

    pub fn is_subset(self, other: SignSet) -> bool {
        self.0 & !other.0 == 0
    }

    pub fn intersection(self, other: SignSet) -> SignSet {
        SignSet(self.0 & other.0)
    }

    pub fn union(self, other: SignSet) -> SignSet {
        SignSet(self.0 | other.0)
    }

    pub fn complement(self) -> SignSet {
        SignSet(!self.0 & 7)
    }

    /// The signs of `-p` when this set holds those of `p`.
    pub fn reflect(self) -> SignSet {
        SignSet((self.0 & 2) | ((self.0 & 1) << 2) | ((self.0 & 4) >> 2))
    }

    /// Whether `{p in this set}` is open for every continuous `p`.
    pub fn is_open(self) -> bool {
        !self.contains(0) || self == SignSet::ALL
    }
}
