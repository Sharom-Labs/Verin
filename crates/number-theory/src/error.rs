use std::fmt;

use cedar_execution::Interrupt;

/// Why a number-theory operation gave no result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NumberTheoryError {
    /// A modulus was zero or negative; moduli are positive.
    NonPositiveModulus,
    /// An even root of a negative number was asked for.
    EvenRootOfNegative,
    /// A root of index zero was asked for.
    ZeroRootIndex,
    /// Zero has no prime factorization.
    FactorizationOfZero,
    /// Two lists that must pair up have different lengths.
    LengthMismatch,
    /// The run stopped the computation; see [`Interrupt`].
    Interrupted(Interrupt),
}

impl From<Interrupt> for NumberTheoryError {
    fn from(interrupt: Interrupt) -> NumberTheoryError {
        NumberTheoryError::Interrupted(interrupt)
    }
}

impl fmt::Display for NumberTheoryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NumberTheoryError::NonPositiveModulus => write!(f, "a modulus must be positive"),
            NumberTheoryError::EvenRootOfNegative => {
                write!(f, "even root of a negative number")
            }
            NumberTheoryError::ZeroRootIndex => write!(f, "the root index must be positive"),
            NumberTheoryError::FactorizationOfZero => {
                write!(f, "zero has no prime factorization")
            }
            NumberTheoryError::LengthMismatch => {
                write!(f, "the residues and moduli have different lengths")
            }
            NumberTheoryError::Interrupted(interrupt) => write!(f, "{interrupt}"),
        }
    }
}

impl std::error::Error for NumberTheoryError {}
