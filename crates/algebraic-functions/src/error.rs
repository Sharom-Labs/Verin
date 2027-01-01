use std::fmt;

use verin_arithmetic::ArithmeticError;
use verin_execution::Interrupt;
use verin_polynomials::PolynomialError;

/// Why a computation stopped without a value. None of these says anything
/// about the integral: a proof that no elementary integral exists is a
/// value, [`Integral::NotElementary`](crate::Integral::NotElementary).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// The run stopped the computation; see [`Interrupt`].
    Interrupted(Interrupt),
    /// The [`Allowance`](crate::Allowance) of the field is used up.
    WorkLimit,
    /// An element without an inverse: zero, or a zero divisor of an
    /// extension whose modulus is reducible.
    NotInvertible,
    /// A polynomial routine could not decide (its own bounded search).
    Undecided,
    /// An input outside what the function accepts.
    InvalidInput(&'static str),
    /// A property that the theory guarantees did not hold.
    Internal(&'static str),
}

pub type Result<T> = std::result::Result<T, Error>;

impl From<Interrupt> for Error {
    fn from(interrupt: Interrupt) -> Error {
        Error::Interrupted(interrupt)
    }
}

impl From<ArithmeticError> for Error {
    fn from(error: ArithmeticError) -> Error {
        match error {
            ArithmeticError::Interrupted(interrupt) => Error::Interrupted(interrupt),
            ArithmeticError::DivisionByZero => Error::NotInvertible,
            _ => Error::Internal("an unexpected arithmetic error"),
        }
    }
}

impl From<PolynomialError> for Error {
    fn from(error: PolynomialError) -> Error {
        match error {
            PolynomialError::Interrupted(interrupt) => Error::Interrupted(interrupt),
            PolynomialError::Undecided => Error::Undecided,
            PolynomialError::DivisionByZero => Error::NotInvertible,
            _ => Error::Internal("an unexpected polynomial error"),
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Interrupted(interrupt) => write!(f, "{interrupt}"),
            Error::WorkLimit => write!(f, "the allowed work is used up"),
            Error::NotInvertible => write!(f, "an element has no inverse"),
            Error::Undecided => write!(
                f,
                "a polynomial computation could not decide within its bounds"
            ),
            Error::InvalidInput(message) | Error::Internal(message) => write!(f, "{message}"),
        }
    }
}

impl std::error::Error for Error {}
