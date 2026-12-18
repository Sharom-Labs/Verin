//! The adapter layer: the only code that knows OSR's file formats.
//!
//! OSR v1 is a pilot (`1.0.0-alpha.1`); when its format changes, this
//! module changes and nothing else does. Readers check what the schema
//! states (`json`, `openmath`, `ruleset`) and the consumer rules of
//! V1-C-001; the compact form (`compact`) is Verin's own lossless
//! notation for the fields Verin uses, written by `just osr-import` for
//! the pinned rule data.

pub mod compact;
pub(crate) mod json;
pub mod openmath;
pub mod ruleset;

use std::fmt;

/// The OSR format version this reader implements. Another version,
/// even a later 1.x pilot, is refused with a request to update the
/// adapter: the pilot does not promise compatibility within 1.x.
pub const SUPPORTED_FORMAT: &str = "1.0.0-alpha.1";

/// A file that is not a valid OSR v1 file, with the place that failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FormatError {
    pub path: String,
    pub message: String,
}

impl FormatError {
    pub(crate) fn at(path: &str, message: impl Into<String>) -> FormatError {
        FormatError {
            path: path.into(),
            message: message.into(),
        }
    }
}

impl fmt::Display for FormatError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.path, self.message)
    }
}

impl std::error::Error for FormatError {}
