use std::cmp::Ordering;
use std::fmt;

use cedar_execution::{Interrupt, Run};

/// An arbitrary-precision integer.
///
/// Invariant: `Small` is used exactly when the value fits in an `i64`, and
/// `Big` magnitudes have no leading zero limbs. Because the representation is
/// unique, derived equality and hashing are value equality and hashing.
#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Integer {
    Small(i64),
    /// Sign and magnitude as little-endian base-2^64 limbs.
    Big { negative: bool, limbs: Vec<u64> },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseIntegerError {
    pub position: usize,
}

impl Integer {
    pub const ZERO: Integer = Integer::Small(0);
    pub const ONE: Integer = Integer::Small(1);

    pub fn from_i64(value: i64) -> Integer {
        Integer::Small(value)
    }

    pub fn from_u64(value: u64) -> Integer {
        todo!("{value}")
    }

    /// Parses an optional sign followed by decimal digits.
    pub fn parse_decimal(text: &str) -> Result<Integer, ParseIntegerError> {
        todo!("{text}")
    }

    pub fn to_decimal(&self) -> String {
        todo!()
    }

    pub fn to_i64(&self) -> Option<i64> {
        match self {
            Integer::Small(v) => Some(*v),
            Integer::Big { .. } => None,
        }
    }

    pub fn is_zero(&self) -> bool {
        matches!(self, Integer::Small(0))
    }

    /// -1, 0, or 1.
    pub fn signum(&self) -> i32 {
        todo!()
    }

    pub fn negate(&self) -> Integer {
        todo!()
    }

    pub fn abs(&self) -> Integer {
        todo!()
    }

    pub fn add(&self, other: &Integer) -> Integer {
        todo!("{other:?}")
    }

    pub fn subtract(&self, other: &Integer) -> Integer {
        todo!("{other:?}")
    }

    /// Cancellable: large products check `run` between limb rows.
    pub fn multiply(&self, other: &Integer, run: &Run) -> Result<Integer, Interrupt> {
        todo!("{other:?} {run:?}")
    }

    /// Quotient rounded toward negative infinity and the matching remainder
    /// (which has the sign of the divisor). `None` when `divisor` is zero.
    pub fn divide_floor(
        &self,
        divisor: &Integer,
        run: &Run,
    ) -> Result<Option<(Integer, Integer)>, Interrupt> {
        todo!("{divisor:?} {run:?}")
    }

    /// Non-negative greatest common divisor; gcd(0, 0) is 0.
    pub fn gcd(&self, other: &Integer, run: &Run) -> Result<Integer, Interrupt> {
        todo!("{other:?} {run:?}")
    }

    pub fn power(&self, exponent: u32, run: &Run) -> Result<Integer, Interrupt> {
        todo!("{exponent} {run:?}")
    }

    /// Number of bits in the magnitude; 0 for zero.
    pub fn bit_length(&self) -> u64 {
        todo!()
    }
}

impl Ord for Integer {
    fn cmp(&self, other: &Integer) -> Ordering {
        todo!("{other:?}")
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
            Integer::Small(v) => write!(f, "{v}"),
            Integer::Big { negative, limbs } => {
                write!(f, "Integer::Big({}{} limbs)", if *negative { "-" } else { "" }, limbs.len())
            }
        }
    }
}
