use std::fmt;

use verin_arithmetic::ArithmeticError;
use verin_execution::Interrupt;

use crate::{Expr, PendingId, Value};

/// The outcome of an algorithm's search, distinct from a derivation `Step`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Attempt {
    pub method: String,
    pub outcome: String,
    pub reason: String,
}

impl Attempt {
    fn into_value(self) -> Value {
        Value::List(vec![
            Value::Text(self.method),
            Value::Text(self.outcome),
            Value::Text(self.reason),
        ])
    }

    fn from_value(value: Value) -> Option<Self> {
        let Value::List(fields) = value else {
            return None;
        };
        let [
            Value::Text(method),
            Value::Text(outcome),
            Value::Text(reason),
        ] = <[Value; 3]>::try_from(fields).ok()?
        else {
            return None;
        };
        Some(Self {
            method,
            outcome,
            reason,
        })
    }
}

/// An unevaluated part and the information needed to retry it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IncompletePart {
    pub part: Expr,
    pub reason: String,
    pub hint: String,
    pub attempts: Vec<Attempt>,
}

impl IncompletePart {
    #[doc(hidden)]
    pub fn from_value(operation: &str, value: Value) -> Result<Self, Error> {
        if let Value::List(mut fields) = value {
            let attempts = match fields.len() {
                3 => Some(Vec::new()),
                4 => match fields.pop() {
                    Some(Value::List(records)) => {
                        records.into_iter().map(Attempt::from_value).collect()
                    }
                    _ => None,
                },
                _ => None,
            };
            if let (
                Some(attempts),
                Ok([Value::Expr(part), Value::Text(reason), Value::Text(hint)]),
            ) = (attempts, <[Value; 3]>::try_from(fields))
            {
                return Ok(Self {
                    part,
                    reason,
                    hint,
                    attempts,
                });
            }
        }
        Err(Error::new(
            ErrorKind::Internal,
            format!("operation `{operation}` returned a malformed incomplete part"),
        ))
    }

    #[doc(hidden)]
    pub fn into_value(self) -> Value {
        Value::List(vec![
            Value::Expr(self.part),
            Value::Text(self.reason),
            Value::Text(self.hint),
            Value::List(self.attempts.into_iter().map(Attempt::into_value).collect()),
        ])
    }
}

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
    /// Internal unwinding signal from a run or an arithmetic kernel.
    /// Operation dispatch converts resource stops to incomplete outcomes.
    #[doc(hidden)]
    Interrupted {
        interrupt: Interrupt,
        resume: Option<PendingId>,
    },
    /// An incomplete value for a call whose typed success cannot hold an expression.
    Incomplete {
        expression: Expr,
        parts: Vec<IncompletePart>,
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
        if let Self::Interrupted { interrupt, .. } = self {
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
            kind: ErrorKind::Interrupted {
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
