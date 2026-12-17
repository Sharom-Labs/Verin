//! Arbitrary-precision integers.

mod arithmetic;
mod decimal;
mod gcd;
mod power;

pub use decimal::ParseIntegerError;

use std::cmp::Ordering;
use std::fmt;

use crate::magnitude;

/// An arbitrary-precision integer.
///
/// Invariant: `Small` is used exactly when the value fits in an `i64`, and
/// `Big` magnitudes have no leading zero limbs. Because the representation is
/// unique, derived equality and hashing are value equality and hashing.
/// Every operation returns a value in this form.
#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Integer {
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
    pub const ZERO: Integer = Integer::Small(0);
    pub const ONE: Integer = Integer::Small(1);

    pub fn from_i64(value: i64) -> Integer {
        Integer::Small(value)
    }

    pub fn from_u64(value: u64) -> Integer {
        if value <= i64::MAX as u64 {
            Integer::Small(value as i64)
        } else {
            Integer::Big {
                negative: false,
                limbs: vec![value],
            }
        }
    }

    pub fn from_i128(value: i128) -> Integer {
        if value >= i64::MIN as i128 && value <= i64::MAX as i128 {
            return Integer::Small(value as i64);
        }
        Integer::from_sign_magnitude(
            value < 0,
            magnitude::from_u128(magnitude::magnitude_of_i128(value)),
        )
    }

    pub fn to_i64(&self) -> Option<i64> {
        match self {
            Integer::Small(value) => Some(*value),
            Integer::Big { .. } => None,
        }
    }

    pub fn to_i128(&self) -> Option<i128> {
        match self {
            Integer::Small(value) => Some(*value as i128),
            Integer::Big { negative, limbs } => {
                let value = match magnitude::to_u128(limbs) {
                    Some(value) => value,
                    None => return None,
                };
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
        matches!(self, Integer::Small(0))
    }

    /// -1, 0, or 1.
    pub fn signum(&self) -> i32 {
        match self {
            Integer::Small(value) => {
                if *value < 0 {
                    -1
                } else if *value > 0 {
                    1
                } else {
                    0
                }
            }
            Integer::Big { negative, .. } => {
                if *negative {
                    -1
                } else {
                    1
                }
            }
        }
    }

    pub fn negate(&self) -> Integer {
        match self {
            Integer::Small(value) => {
                if *value == i64::MIN {
                    Integer::Big {
                        negative: false,
                        limbs: vec![MINIMUM_SMALL_MAGNITUDE],
                    }
                } else {
                    Integer::Small(-*value)
                }
            }
            Integer::Big { negative, limbs } => {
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
        match self {
            Integer::Small(value) => {
                64 - magnitude::leading_zero_bits(magnitude::magnitude_of_i64(*value)) as u64
            }
            Integer::Big { limbs, .. } => magnitude::bit_length(limbs),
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
                return Integer::Small(limb as i64);
            }
            if negative && limb < MINIMUM_SMALL_MAGNITUDE {
                return Integer::Small(-(limb as i64));
            }
            if negative && limb == MINIMUM_SMALL_MAGNITUDE {
                return Integer::Small(i64::MIN);
            }
        }
        Integer::Big { negative, limbs }
    }

    /// Whether the value is below zero.
    pub(crate) fn is_negative(&self) -> bool {
        match self {
            Integer::Small(value) => *value < 0,
            Integer::Big { negative, .. } => *negative,
        }
    }

    /// The magnitude as limbs.
    pub(crate) fn magnitude(&self) -> Vec<u64> {
        match self {
            Integer::Small(value) => {
                let mut limbs = Vec::with_capacity(1);
                if *value != 0 {
                    limbs.push(magnitude::magnitude_of_i64(*value));
                }
                limbs
            }
            Integer::Big { limbs, .. } => limbs.clone(),
        }
    }
}

impl Ord for Integer {
    fn cmp(&self, other: &Integer) -> Ordering {
        match (self, other) {
            (Integer::Small(left), Integer::Small(right)) => left.cmp(right),
            // A `Big` value lies outside the `i64` range, so its sign decides.
            (Integer::Small(_), Integer::Big { negative, .. }) => {
                if *negative {
                    Ordering::Greater
                } else {
                    Ordering::Less
                }
            }
            (Integer::Big { negative, .. }, Integer::Small(_)) => {
                if *negative {
                    Ordering::Less
                } else {
                    Ordering::Greater
                }
            }
            (
                Integer::Big {
                    negative: left_negative,
                    limbs: left_limbs,
                },
                Integer::Big {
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
        match self {
            Integer::Small(value) => write!(f, "{value}"),
            Integer::Big { negative, limbs } => {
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
