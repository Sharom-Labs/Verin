//! Arbitrary-precision integers.

mod arithmetic;
mod bits;
mod decimal;
mod gcd;
#[cfg(verin_gmp)]
#[allow(unsafe_code)]
mod gmp;
pub(crate) mod owned;
mod power;
mod wide;

pub use decimal::ParseIntegerError;
pub(crate) use gcd::binary_gcd;

use std::borrow::Cow;
use std::cmp::Ordering;
use std::fmt;

use crate::magnitude;

/// An arbitrary-precision integer.
///
/// The representation is private and unique, so derived equality and
/// hashing are value equality and hashing.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Integer {
    representation: Representation,
}

/// Invariant: `Small` is used exactly when the value fits in an `i64`, and
/// `Big` magnitudes have no leading zero limbs. Every operation returns a
/// value in this form.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Representation {
    Small(i64),
    /// Sign and magnitude as little-endian base-2^64 limbs.
    Big {
        negative: bool,
        limbs: Vec<u64>,
    },
}

/// 2^63, the magnitude of `i64::MIN`.
const MINIMUM_SMALL_MAGNITUDE: u64 = 1 << 63;

impl Integer {
    pub const ZERO: Integer = Integer::small(0);
    pub const ONE: Integer = Integer::small(1);

    pub fn from_i64(value: i64) -> Integer {
        Integer::small(value)
    }

    /// The integer with this sign and magnitude, given as little-endian
    /// base-2^64 limbs (leading zero limbs are allowed). Zero is never
    /// negative, so `negative` is ignored for a zero magnitude.
    pub fn from_sign_and_limbs(negative: bool, limbs: Vec<u64>) -> Integer {
        Integer::from_sign_magnitude(negative, limbs)
    }

    /// The magnitude as little-endian base-2^64 limbs with no leading zero
    /// limb; empty for zero. Borrowed for values beyond the `i64` range.
    pub fn magnitude_limbs(&self) -> Cow<'_, [u64]> {
        match &self.representation {
            Representation::Small(_) => Cow::Owned(self.magnitude()),
            Representation::Big { limbs, .. } => Cow::Borrowed(limbs),
        }
    }

    /// Whether the value is below zero.
    pub fn is_negative(&self) -> bool {
        match &self.representation {
            Representation::Small(value) => *value < 0,
            Representation::Big { negative, .. } => *negative,
        }
    }

    pub(crate) const fn small(value: i64) -> Integer {
        Integer {
            representation: Representation::Small(value),
        }
    }

    pub fn from_u64(value: u64) -> Integer {
        if value <= i64::MAX as u64 {
            Integer::small(value as i64)
        } else {
            Integer {
                representation: Representation::Big {
                    negative: false,
                    limbs: vec![value],
                },
            }
        }
    }

    pub fn from_i128(value: i128) -> Integer {
        if value >= i64::MIN as i128 && value <= i64::MAX as i128 {
            return Integer::small(value as i64);
        }
        Integer::from_sign_magnitude(
            value < 0,
            magnitude::from_u128(magnitude::magnitude_of_i128(value)),
        )
    }

    pub fn to_i64(&self) -> Option<i64> {
        match &self.representation {
            Representation::Small(value) => Some(*value),
            Representation::Big { .. } => None,
        }
    }

    pub fn to_i128(&self) -> Option<i128> {
        match &self.representation {
            Representation::Small(value) => Some(*value as i128),
            Representation::Big { negative, limbs } => {
                if limbs.len() > 2 {
                    return None;
                }
                let value = magnitude::to_u128(limbs).unwrap_or(0);
                if !*negative && value <= i128::MAX as u128 {
                    Some(value as i128)
                } else if *negative && value <= i128::MAX as u128 {
                    Some(-(value as i128))
                } else if *negative && value == i128::MAX as u128 + 1 {
                    Some(i128::MIN)
                } else {
                    None
                }
            }
        }
    }

    pub fn is_zero(&self) -> bool {
        matches!(self.representation, Representation::Small(0))
    }

    /// -1, 0, or 1.
    pub fn signum(&self) -> i32 {
        match &self.representation {
            Representation::Small(value) => {
                if *value < 0 {
                    -1
                } else if *value > 0 {
                    1
                } else {
                    0
                }
            }
            Representation::Big { negative, .. } => {
                if *negative {
                    -1
                } else {
                    1
                }
            }
        }
    }

    pub fn negate(&self) -> Integer {
        match &self.representation {
            Representation::Small(value) => {
                if *value == i64::MIN {
                    Integer {
                        representation: Representation::Big {
                            negative: false,
                            limbs: vec![MINIMUM_SMALL_MAGNITUDE],
                        },
                    }
                } else {
                    Integer::small(-*value)
                }
            }
            Representation::Big { negative, limbs } => {
                Integer::from_sign_magnitude(!*negative, limbs.clone())
            }
        }
    }

    pub fn abs(&self) -> Integer {
        if self.is_negative() {
            self.negate()
        } else {
            self.clone()
        }
    }

    /// Number of bits in the magnitude; 0 for zero.
    pub fn bit_length(&self) -> u64 {
        match &self.representation {
            Representation::Small(value) => {
                64 - magnitude::leading_zero_bits(magnitude::magnitude_of_i64(*value)) as u64
            }
            Representation::Big { limbs, .. } => magnitude::bit_length(limbs),
        }
    }

    /// Builds the unique representation of a sign and a magnitude (which may
    /// have leading zero limbs). Zero is never negative.
    pub(crate) fn from_sign_magnitude(negative: bool, limbs: Vec<u64>) -> Integer {
        let mut limbs = limbs;
        magnitude::trim(&mut limbs);
        if limbs.is_empty() {
            return Integer::ZERO;
        }
        if limbs.len() == 1 {
            let limb = limbs[0];
            if !negative && limb <= i64::MAX as u64 {
                return Integer::small(limb as i64);
            }
            if negative && limb < MINIMUM_SMALL_MAGNITUDE {
                return Integer::small(-(limb as i64));
            }
            if negative && limb == MINIMUM_SMALL_MAGNITUDE {
                return Integer::small(i64::MIN);
            }
        }
        Integer {
            representation: Representation::Big { negative, limbs },
        }
    }

    /// Borrow big magnitudes directly. A nonzero Small needs one word of
    /// caller-owned storage so the returned slice never needs a heap buffer.
    pub(crate) fn words<'a>(&'a self, scratch: &'a mut [u64; 1]) -> &'a [u64] {
        match &self.representation {
            Representation::Big { limbs, .. } => limbs,
            Representation::Small(0) => &[],
            Representation::Small(value) => {
                scratch[0] = magnitude::magnitude_of_i64(*value);
                scratch
            }
        }
    }

    /// Transfer the limb buffer of a temporary to the next arithmetic step.
    fn into_magnitude(self) -> Vec<u64> {
        match self.representation {
            Representation::Small(value) => Integer::small(value).magnitude(),
            Representation::Big { limbs, .. } => limbs,
        }
    }

    /// The magnitude as limbs.
    pub fn magnitude(&self) -> Vec<u64> {
        match &self.representation {
            Representation::Small(value) => {
                let mut limbs = Vec::with_capacity(1);
                if *value != 0 {
                    limbs.push(magnitude::magnitude_of_i64(*value));
                }
                limbs
            }
            Representation::Big { limbs, .. } => limbs.clone(),
        }
    }
}

impl Ord for Integer {
    fn cmp(&self, other: &Integer) -> Ordering {
        match (&self.representation, &other.representation) {
            (Representation::Small(left), Representation::Small(right)) => left.cmp(right),
            // A `Big` value lies outside the `i64` range, so its sign decides.
            (Representation::Small(_), Representation::Big { negative, .. }) => {
                if *negative {
                    Ordering::Greater
                } else {
                    Ordering::Less
                }
            }
            (Representation::Big { negative, .. }, Representation::Small(_)) => {
                if *negative {
                    Ordering::Less
                } else {
                    Ordering::Greater
                }
            }
            (
                Representation::Big {
                    negative: left_negative,
                    limbs: left_limbs,
                },
                Representation::Big {
                    negative: right_negative,
                    limbs: right_limbs,
                },
            ) => {
                if *left_negative != *right_negative {
                    return if *left_negative {
                        Ordering::Less
                    } else {
                        Ordering::Greater
                    };
                }
                let by_magnitude = magnitude::compare(left_limbs, right_limbs);
                if !*left_negative {
                    return by_magnitude;
                }
                match by_magnitude {
                    Ordering::Less => Ordering::Greater,
                    Ordering::Equal => Ordering::Equal,
                    Ordering::Greater => Ordering::Less,
                }
            }
        }
    }
}

impl PartialOrd for Integer {
    fn partial_cmp(&self, other: &Integer) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Debug for Integer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.representation {
            Representation::Small(value) => write!(f, "{value}"),
            Representation::Big { negative, limbs } => {
                write!(
                    f,
                    "Integer::Big({}{} limbs)",
                    if *negative { "-" } else { "" },
                    limbs.len()
                )
            }
        }
    }
}

impl fmt::Display for Integer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_decimal())
    }
}
