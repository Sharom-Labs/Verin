//! Versioned binary formats: certificates (`CERT`) and recorded steps
//! (`STEP`), plus the shared header and value encoding that formats in
//! other crates build on ([`ValueWriter`], [`ValueReader`]). See
//! docs/design/formats.md for the rules every Verin format follows; the
//! layouts are documented in the modules that write them. Also what the
//! formats hold beyond the kernel's types: [`RecordedStep`] and the names of
//! the [`theorems`] a certificate may cite.
//!
//! Its own crate, apart from `verin-checking`, so that storage and the C
//! bindings, which only read and write these formats, build without waiting
//! for the checkers.
//!
//! Every format starts with the same 16-byte header: the 8-byte Verin
//! magic, a 4-byte ASCII tag naming the format, and the format version as a
//! little-endian `u32`. Readers reject other magics, tags, and versions with
//! an error naming what they found.

mod certificate;
mod expressions;
mod primitives;
mod steps;
pub mod theorems;
mod values;

use verin_kernel::{ConstructionStep, Error, ErrorKind, Step};

pub use certificate::{read_certificate, write_certificate};
pub use steps::{read_steps, write_steps};
pub use values::{ValueReader, ValueWriter};

/// One recorded step, in the order it finished: inner steps (the
/// constructions an operation performed) come before the operation's own.
#[derive(Clone, Debug, PartialEq)]
pub enum RecordedStep {
    /// A dispatched operation call.
    Operation(Step),
    /// A construction whose rule cited theorems.
    Construction(ConstructionStep),
}

/// The first bytes of every Verin binary format. The high first byte and
/// the CR LF catch text-mode transfers, as in PNG.
pub const MAGIC: [u8; 8] = [0x89, b'C', b'E', b'D', b'A', b'R', b'\r', b'\n'];

/// Tag and version of the certificate format.
pub const CERTIFICATE_TAG: [u8; 4] = *b"CERT";
pub const CERTIFICATE_VERSION: u32 = 1;

/// Tag and version of the recorded-steps format.
pub const STEPS_TAG: [u8; 4] = *b"STEP";
pub const STEPS_VERSION: u32 = 1;

/// The 16-byte header of a Verin format: the magic, the tag, and the
/// version (little-endian).
pub fn header(tag: [u8; 4], version: u32) -> Vec<u8> {
    let mut bytes = MAGIC.to_vec();
    bytes.extend_from_slice(&tag);
    bytes.extend_from_slice(&version.to_le_bytes());
    bytes
}

pub(crate) fn invalid(message: impl Into<String>) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "bytes".into(),
        },
        message,
    )
}

/// Checks the header and returns the body. Another magic, tag, or version
/// is an error naming what was found and what this build reads.
pub fn body(bytes: &[u8], tag: [u8; 4], version: u32) -> Result<&[u8], Error> {
    let name = String::from_utf8_lossy(&tag).into_owned();
    if bytes.len() < 16 || bytes[..8] != MAGIC {
        return Err(invalid(format!(
            "these bytes are not a Verin format (expected the Verin magic, then '{name}')"
        )));
    }
    if bytes[8..12] != tag {
        return Err(invalid(format!(
            "these bytes are the Verin format '{}', not '{name}'",
            String::from_utf8_lossy(&bytes[8..12])
        )));
    }
    let found = u32::from_le_bytes([bytes[12], bytes[13], bytes[14], bytes[15]]);
    if found != version {
        return Err(invalid(format!(
            "these bytes are version {found} of the Verin format '{name}'; this build reads version {version}"
        )));
    }
    Ok(&bytes[16..])
}
