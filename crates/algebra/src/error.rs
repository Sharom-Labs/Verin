//! Errors this area raises, built in one place so messages stay consistent.

use verin_kernel::{Error, ErrorKind};
use verin_polynomials::PolynomialError;

/// A polynomial error from the polynomial core. Interruptions keep their
/// kind (time, memory, cancel); anything else is a bug in Verin, since this
/// area only asks for operations whose preconditions it has checked.
pub(crate) fn from_polynomial(error: PolynomialError) -> Error {
    match error {
        PolynomialError::Interrupted(interrupt) => Error::from(interrupt),
        PolynomialError::Undecided => Error::new(
            ErrorKind::SolutionNotFound,
            "the polynomial computation exceeds the supported dense workspace and no sparse result was established",
        ),
        PolynomialError::ExponentOverflow => Error::new(
            ErrorKind::InvalidArgument {
                parameter: "expression".into(),
            },
            "an exponent is too large: polynomial exponents must stay below 2^32",
        ),
        other => Error::new(
            ErrorKind::Internal,
            format!("the polynomial core reported an unexpected error: {other}"),
        ),
    }
}

pub(crate) fn not_polynomial(operation: &str, why: &str) -> Error {
    Error::new(
        ErrorKind::NotPolynomial,
        format!(
            "{operation} needs polynomials, but {why}; for rational functions use cancel or together first"
        ),
    )
}

pub(crate) fn invalid_arguments(operation: &str, expected: &str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "expression".into(),
        },
        format!("{operation} takes {expected}"),
    )
}

pub(crate) fn internal(message: &str) -> Error {
    Error::new(ErrorKind::Internal, message)
}
