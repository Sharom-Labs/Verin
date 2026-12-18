use std::fmt;

use verin_execution::Interrupt;

/// Why an arithmetic operation that can divide gave no result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ArithmeticError {
    /// The divisor (or the value to invert) was zero.
    DivisionByZero,
    /// The square root of a negative number was asked for.
    SquareRootOfNegative,
    /// A precision of zero bits was asked for; the smallest is one bit.
    ZeroPrecision,
    /// A binary exponent left the `i64` range.
    ExponentOutOfRange,
    /// A ball radius was negative.
    NegativeRadius,
    /// A ball was too wide to decide the result: the divisor ball contains
    /// zero, or a square root's ball contains both negative and positive
    /// numbers. More precision may decide it.
    NotDetermined,
    /// The run stopped the computation; see [`Interrupt`].
    Interrupted(Interrupt),
}

impl From<Interrupt> for ArithmeticError {
    fn from(interrupt: Interrupt) -> ArithmeticError {
        ArithmeticError::Interrupted(interrupt)
    }
}

impl fmt::Display for ArithmeticError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ArithmeticError::DivisionByZero => write!(f, "division by zero"),
            ArithmeticError::SquareRootOfNegative => {
                write!(f, "square root of a negative number")
            }
            ArithmeticError::ZeroPrecision => {
                write!(f, "precision must be at least one bit")
            }
            ArithmeticError::ExponentOutOfRange => {
                write!(f, "binary exponent outside the i64 range")
            }
            ArithmeticError::NegativeRadius => write!(f, "ball radius is negative"),
            ArithmeticError::NotDetermined => write!(
                f,
                "the ball is too wide to decide the result; raise the precision"
            ),
            ArithmeticError::Interrupted(interrupt) => write!(f, "{interrupt}"),
        }
    }
}

impl std::error::Error for ArithmeticError {}
