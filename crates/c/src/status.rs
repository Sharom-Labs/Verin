//! Status codes and error kinds: the numbers in the header.
//!
//! Every function that can fail returns a status: 0 for success, otherwise
//! the error's category, one per branch of the error tree
//! (docs/design/errors.md). The leaf is the error kind, numbered so that
//! `kind / 100` is its category. The numbers are part of the ABI: never
//! renumber, only add.

use verin::{ErrorKind, InterruptKind};

/// `verin_status` in C.
pub type Status = i32;

pub const OK: Status = 0;
pub const MATHEMATICAL_ERROR: Status = 1;
pub const NOT_FOUND: Status = 2;
pub const LIMIT_REACHED: Status = 3;
pub const EVIDENCE_ERROR: Status = 4;
pub const USAGE_ERROR: Status = 5;
pub const INTERNAL_ERROR: Status = 6;

/// The name of a status, as in the error tree.
pub fn status_name(status: Status) -> Option<&'static std::ffi::CStr> {
    Some(match status {
        OK => c"Ok",
        MATHEMATICAL_ERROR => c"MathematicalError",
        NOT_FOUND => c"NotFound",
        LIMIT_REACHED => c"LimitReached",
        EVIDENCE_ERROR => c"EvidenceError",
        USAGE_ERROR => c"UsageError",
        INTERNAL_ERROR => c"InternalError",
        _ => return None,
    })
}

/// An error kind's number and its name (the Python class name).
pub fn kind(kind: &ErrorKind) -> (i32, &'static std::ffi::CStr) {
    match kind {
        ErrorKind::Undefined { .. } => (101, c"Undefined"),
        ErrorKind::SingularMatrix => (103, c"SingularMatrix"),
        ErrorKind::NotDiagonalizable => (104, c"NotDiagonalizable"),
        ErrorKind::SolutionNotFound => (201, c"SolutionNotFound"),
        ErrorKind::IntegralNotFound => (202, c"IntegralNotFound"),
        ErrorKind::RewriteNotFound => (203, c"RewriteNotFound"),
        ErrorKind::PrecisionNotReached => (401, c"PrecisionNotReached"),
        ErrorKind::InsufficientEvidence => (402, c"InsufficientEvidence"),
        ErrorKind::NameConflict { .. } => (501, c"NameConflict"),
        ErrorKind::WorkspaceMismatch => (502, c"WorkspaceMismatch"),
        ErrorKind::StaleHandle => (503, c"StaleExpression"),
        ErrorKind::ShapeMismatch => (504, c"ShapeMismatch"),
        ErrorKind::NotPolynomial => (505, c"NotPolynomial"),
        ErrorKind::InvalidArgument { parameter } if parameter == "solution" => {
            (506, c"SolutionShapeError")
        }
        ErrorKind::InvalidArgument { .. } => (506, c"InvalidArgument"),
        ErrorKind::UnknownName { .. } => (507, c"UnknownName"),
        ErrorKind::ClaimRefuted { .. } => (601, c"ClaimRefuted"),
        ErrorKind::Internal => (600, c"InternalError"),
        other => match other
            .interruption()
            .expect("error kind must have a binding translation")
            .kind
        {
            InterruptKind::TimeLimit { .. } => (301, c"TimeLimitReached"),
            InterruptKind::MemoryLimit { .. } | InterruptKind::EngineMemoryLimit { .. } => {
                (302, c"MemoryLimitReached")
            }
            InterruptKind::Cancelled => (303, c"Cancelled"),
        },
    }
}

/// The status a failed call with this error returns: its category.
pub fn category(error: &ErrorKind) -> Status {
    kind(error).0 / 100
}
