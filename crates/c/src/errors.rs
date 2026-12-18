//! `verin_error`: the last error of a context, with its text ready as
//! NUL-terminated strings so the accessors only hand out pointers.

use std::ffi::{CStr, CString};

use verin::{Error, ErrorKind, Expr};

use crate::status::{self, Status};

/// What a failed call left in its context, until the next call on it.
pub struct ErrorRecord {
    pub error: Error,
    pub(crate) resume: Option<Expr>,
    pub message: CString,
    pub name: Option<CString>,
    pub parameter: Option<CString>,
    pub suggestions: Vec<CString>,
}

/// Text from the engine as a C string. Engine text never holds NUL bytes;
/// if one ever did, it is shown as U+FFFD rather than cutting the text short.
fn c_string(text: &str) -> CString {
    CString::new(text.replace('\0', "\u{fffd}")).unwrap_or_default()
}

impl ErrorRecord {
    pub fn new(error: Error) -> ErrorRecord {
        let (name, parameter, suggestions) = match &error.kind {
            ErrorKind::UnknownName { name, suggestions } => (
                Some(c_string(name)),
                None,
                suggestions.iter().map(|text| c_string(text)).collect(),
            ),
            ErrorKind::NameConflict { name } => (Some(c_string(name)), None, Vec::new()),
            ErrorKind::InvalidArgument { parameter } => {
                (None, Some(c_string(parameter)), Vec::new())
            }
            _ => (None, None, Vec::new()),
        };
        let resume = match &error.kind {
            ErrorKind::Incomplete { expression, .. } => Some(*expression),
            _ => None,
        };
        ErrorRecord {
            resume,
            message: c_string(&error.message),
            error,
            name,
            parameter,
            suggestions,
        }
    }

    pub fn category(&self) -> Status {
        status::category(&self.error.kind)
    }

    pub fn kind(&self) -> i32 {
        status::kind(&self.error.kind).0
    }

    pub fn kind_name(&self) -> &'static CStr {
        status::kind(&self.error.kind).1
    }

    /// The failed condition of `Undefined`, if known.
    pub fn condition(&self) -> Option<Expr> {
        match self.error.kind {
            ErrorKind::Undefined { condition } => condition,
            _ => None,
        }
    }

    /// The refuted claim of `ClaimRefuted`.
    pub fn claim(&self) -> Option<Expr> {
        match self.error.kind {
            ErrorKind::ClaimRefuted { claim, .. } => Some(claim),
            _ => None,
        }
    }

    pub fn counterexample(&self) -> Option<Expr> {
        match self.error.kind {
            ErrorKind::ClaimRefuted { counterexample, .. } => counterexample,
            _ => None,
        }
    }
}
