use std::fmt;

use verin_arithmetic::ArithmeticError;
use verin_execution::Interrupt;

use crate::{Expr, PendingId};

/// Every error Verin raises. Mirrors the public hierarchy; each also maps to
/// the matching Python built-in exception in the binding.
#[derive(Clone, Debug, PartialEq)]
pub struct Error {
    pub kind: ErrorKind,
    /// What to do next: the closest valid spelling, the failed condition, the
    /// limit and what was measured, or the install command.
    pub message: String,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ErrorKind {
    // MathematicalError: the answer provably does not exist.
    Undefined {
        condition: Option<Expr>,
    },
    SingularMatrix,
    NotDiagonalizable,
    // NotFound: the engine could not find it; it may exist.
    SolutionNotFound,
    IntegralNotFound,
    RewriteNotFound,
    // LimitReached: a resource ran out; the computation can resume.
    LimitReached {
        interrupt: Interrupt,
        resume: Option<PendingId>,
    },
    // EvidenceError: the answer cannot be vouched for as asked.
    PrecisionNotReached,
    InsufficientEvidence,
    // UsageError: a mistake in how something was called.
    NameConflict {
        name: String,
    },
    WorkspaceMismatch,
    StaleHandle,
    ShapeMismatch,
    NotPolynomial,
    InvalidArgument {
        parameter: String,
    },
    UnknownName {
        name: String,
        suggestions: Vec<String>,
    },
    // InternalError: a bug in Verin.
    ClaimRefuted {
        claim: Expr,
        counterexample: Option<Expr>,
    },
    Internal,
}

impl ErrorKind {
    /// Details of an interruption from an engine poll, without depending
    /// on the transport used to propagate it through a computation.
    #[doc(hidden)]
    #[must_use]
    pub fn interruption(&self) -> Option<&Interrupt> {
        if let Self::LimitReached { interrupt, .. } = self {
            Some(interrupt)
        } else {
            None
        }
    }
}

impl Error {
    pub fn new(kind: ErrorKind, message: impl Into<String>) -> Error {
        Error {
            kind,
            message: message.into(),
        }
    }
}

impl From<Interrupt> for Error {
    fn from(interrupt: Interrupt) -> Error {
        let message = interrupt.to_string();
        Error {
            kind: ErrorKind::LimitReached {
                interrupt,
                resume: None,
            },
            message,
        }
    }
}

impl From<ArithmeticError> for Error {
    fn from(error: ArithmeticError) -> Error {
        match error {
            ArithmeticError::DivisionByZero => {
                Error::new(ErrorKind::Undefined { condition: None }, "division by zero")
            }
            ArithmeticError::SquareRootOfNegative => {
                Error::new(ErrorKind::Undefined { condition: None }, error.to_string())
            }
            ArithmeticError::ZeroPrecision => invalid_argument("precision", &error),
            ArithmeticError::ExponentOutOfRange => invalid_argument("exponent", &error),
            ArithmeticError::NegativeRadius => invalid_argument("radius", &error),
            // A ball too wide to decide: more precision is the remedy.
            ArithmeticError::NotDetermined => {
                Error::new(ErrorKind::PrecisionNotReached, error.to_string())
            }
            ArithmeticError::Interrupted(interrupt) => Error::from(interrupt),
        }
    }
}

fn invalid_argument(parameter: &str, error: &ArithmeticError) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.to_string(),
        },
        error.to_string(),
    )
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for Error {}
