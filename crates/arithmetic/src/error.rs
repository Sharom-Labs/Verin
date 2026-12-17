use std::fmt;

use cedar_execution::Interrupt;

/// Why an arithmetic operation that can divide gave no result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ArithmeticError {
    /// The divisor (or the value to invert) was zero.
    DivisionByZero,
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
            ArithmeticError::Interrupted(interrupt) => write!(f, "{interrupt}"),
        }
    }
}

impl std::error::Error for ArithmeticError {}
