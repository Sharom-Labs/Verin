//! The cache entry format, tag `CACH`, version 1: one stored result.
//!
//! After the 16-byte header:
//!
//! 1. the checksum (16 bytes, a little-endian `u128`) of every byte after
//!    it (see `hash.rs`);
//! 2. the entry's key (16 bytes, little-endian);
//! 3. the build identity that wrote it (16 bytes, little-endian);
//! 4. a value body (`cedar_checking::format::ValueWriter`): the expression
//!    table, then the operation's exact name, the argument count and the
//!    arguments, the result, and the steps (0, or 1, the step count, and
//!    the steps as in `STEP`).
//!
//! The arguments are stored so that a hit is confirmed against the call
//! itself, not only its key. A file whose checksum, key, identity, or body
//! does not check out is a miss.

use cedar_checking::RecordedStep;
use cedar_checking::format::{ValueReader, ValueWriter, body, header};
use cedar_kernel::{Ctx, Error, OperationId, Value};

use crate::hash::checksum;
use crate::identity::BuildIdentity;

pub const ENTRY_TAG: [u8; 4] = *b"CACH";
pub const ENTRY_VERSION: u32 = 1;

const FIXED: usize = 48;

/// One stored result, decoded into a workspace.
#[derive(Debug, PartialEq)]
pub(crate) struct StoredResult {
    pub(crate) operation: String,
    pub(crate) arguments: Vec<Value>,
    pub(crate) output: Value,
    pub(crate) steps: Option<Vec<RecordedStep>>,
}

/// Encodes an entry. Fails for values the format cannot hold (pending
/// values, fresh symbols): such results are not cached.
pub(crate) fn write_entry(
    ctx: &Ctx<'_>,
    key: u128,
    identity: BuildIdentity,
    operation: OperationId,
    arguments: &[Value],
    output: &Value,
    steps: Option<&[RecordedStep]>,
) -> Result<Vec<u8>, Error> {
    let mut writer = ValueWriter::new(ctx);
    writer.text(ctx.registry().operation_name(operation));
    writer.unsigned(arguments.len() as u64);
    for argument in arguments {
        writer.value(argument)?;
    }
    writer.value(output)?;
    match steps {
        None => writer.byte(0),
        Some(steps) => {
            writer.byte(1);
            writer.unsigned(steps.len() as u64);
            for step in steps {
                writer.step(step)?;
            }
        }
    }
    let mut rest = Vec::new();
    rest.extend_from_slice(&key.to_le_bytes());
    rest.extend_from_slice(&identity.0.to_le_bytes());
    rest.extend_from_slice(&writer.finish());
    let mut bytes = header(ENTRY_TAG, ENTRY_VERSION);
    bytes.extend_from_slice(&checksum(&rest).to_le_bytes());
    bytes.extend_from_slice(&rest);
    Ok(bytes)
}

/// An entry whose header and checksum check out.
pub(crate) struct VerifiedEntry<'b> {
    pub(crate) key: u128,
    pub(crate) identity: BuildIdentity,
    pub(crate) body: &'b [u8],
}

/// Checks the header and the checksum; `None` for anything else.
pub(crate) fn verify(bytes: &[u8]) -> Option<VerifiedEntry<'_>> {
    let after = body(bytes, ENTRY_TAG, ENTRY_VERSION).ok()?;
    if after.len() < FIXED {
        return None;
    }
    let (stored, rest) = after.split_at(16);
    if u128::from_le_bytes(stored.try_into().ok()?) != checksum(rest) {
        return None;
    }
    let key = u128::from_le_bytes(rest[..16].try_into().ok()?);
    let identity = BuildIdentity(u128::from_le_bytes(rest[16..32].try_into().ok()?));
    Some(VerifiedEntry {
        key,
        identity,
        body: &rest[32..],
    })
}

/// Decodes a verified entry's body into the context's workspace.
pub(crate) fn read_body(ctx: &Ctx<'_>, body: &[u8]) -> Result<StoredResult, Error> {
    let mut reader = ValueReader::new(ctx, body)?;
    let operation = reader.text()?;
    let count = reader.length()?;
    let arguments = (0..count)
        .map(|_| reader.value(ctx))
        .collect::<Result<Vec<_>, _>>()?;
    let output = reader.value(ctx)?;
    let steps = match reader.byte()? {
        0 => None,
        1 => {
            let count = reader.length()?;
            Some(
                (0..count)
                    .map(|_| reader.step(ctx))
                    .collect::<Result<Vec<_>, _>>()?,
            )
        }
        _ => return Err(crate::invalid("a cache entry has an invalid steps marker")),
    };
    reader.finish()?;
    Ok(StoredResult {
        operation,
        arguments,
        output,
        steps,
    })
}
