//! The cache entry format, tag `CACH`, version 5: one stored result or checkpoint.
//!
//! After the 16-byte header:
//!
//! 1. the checksum (16 bytes, a little-endian `u128`) of every byte after
//!    it (see `hash.rs`);
//! 2. the entry's key (16 bytes, little-endian);
//! 3. the build identity that wrote it (16 bytes, little-endian);
//! 4. the call it answers: a length (8 bytes, little-endian) and that many
//!    bytes, a value body (`verin_format::ValueWriter`) of the operation's
//!    exact name, the settings that can change its result (the precision in
//!    bits and the rounding's number), the argument count, and the
//!    arguments;
//! 5. a second value body: an outcome tag (0 value, 1 definitive error,
//!    2 checkpoint), its body, and the steps (0, or 1, the step count, and
//!    the steps as in `STEP`).
//!
//! The call is stored so that a hit is confirmed against the call itself:
//! its key is a hash, which another call can share. It is compared as bytes,
//! which are equal exactly for equal calls, and before anything else is
//! read: reading defines symbols, and those of another call must not enter
//! the workspace, where their domains could contradict later definitions. A
//! file whose checksum, key, identity, call, or body does not check out is a
//! miss.

use verin_format::RecordedStep;
use verin_format::{ValueReader, ValueWriter, body, header};
use verin_kernel::{Ctx, Error, ErrorKind, OperationId, Value};

use crate::hash::checksum;
use crate::identity::BuildIdentity;

pub const ENTRY_TAG: [u8; 4] = *b"CACH";
pub const ENTRY_VERSION: u32 = 5;

/// The checksum, the key, the identity, and the length of the call.
const FIXED: usize = 56;

/// One stored result, decoded into a workspace.
#[derive(Debug, PartialEq)]
pub(crate) struct StoredResult {
    pub(crate) output: Outcome,
    pub(crate) steps: Option<Vec<RecordedStep>>,
}

/// A call, as an entry stores it: equal bytes exactly for the same operation
/// with equal arguments under settings that give the same result, whatever
/// the workspace. Fails for arguments that the format cannot hold.
pub(crate) fn write_call(
    ctx: &Ctx<'_>,
    operation: OperationId,
    arguments: &[Value],
) -> Result<Vec<u8>, Error> {
    let mut writer = ValueWriter::new(ctx).with_storage_nodes();
    writer.text(ctx.registry().operation_name(operation));
    let (precision, rounding) = ctx.settings().result_key();
    writer.unsigned(u64::from(precision));
    writer.byte(rounding as u8);
    writer.unsigned(arguments.len() as u64);
    for argument in arguments {
        writer.value(argument)?;
    }
    Ok(writer.finish())
}

#[derive(Debug, PartialEq)]
pub(crate) enum Outcome {
    Finished(Result<Value, Error>),
    Checkpoint(Value),
}

pub(crate) enum WriteOutcome<'a> {
    Finished(&'a Result<Value, Error>),
    Checkpoint(&'a Value),
}

/// Encodes an entry. Pending values and errors not known to be definitive
/// are not saved as finished results.
pub(crate) fn write_entry(
    ctx: &Ctx<'_>,
    key: u128,
    identity: BuildIdentity,
    operation: OperationId,
    arguments: &[Value],
    output: WriteOutcome<'_>,
    steps: Option<&[RecordedStep]>,
) -> Result<Vec<u8>, Error> {
    let call = write_call(ctx, operation, arguments)?;
    let mut writer = ValueWriter::new(ctx).with_storage_nodes();
    match output {
        WriteOutcome::Finished(Ok(value)) => {
            writer.byte(0);
            writer.value(value)?;
        }
        WriteOutcome::Finished(Err(error)) => {
            writer.byte(1);
            write_error(&mut writer, error)?;
        }
        WriteOutcome::Checkpoint(state) => {
            writer.byte(2);
            writer.value(state)?;
        }
    }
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
    rest.extend_from_slice(&(call.len() as u64).to_le_bytes());
    rest.extend_from_slice(&call);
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
    /// See [`write_call`].
    pub(crate) call: &'b [u8],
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
    let length = u64::from_le_bytes(rest[32..40].try_into().ok()?);
    let (call, body) = rest[40..].split_at_checked(usize::try_from(length).ok()?)?;
    Some(VerifiedEntry {
        key,
        identity,
        call,
        body,
    })
}

/// Decodes a verified entry's body into the context's workspace.
pub(crate) fn read_body(ctx: &Ctx<'_>, body: &[u8]) -> Result<StoredResult, Error> {
    let mut reader = ValueReader::with_storage_nodes(ctx, body)?;
    let output = match reader.byte()? {
        0 => Outcome::Finished(Ok(reader.value(ctx)?)),
        1 => Outcome::Finished(Err(read_error(&mut reader)?)),
        2 => Outcome::Checkpoint(reader.value(ctx)?),
        _ => return Err(crate::invalid("a cache entry has an invalid outcome tag")),
    };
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
    Ok(StoredResult { output, steps })
}

// Only deterministic mathematical and search verdicts are eligible. Do
// not persist limits, evidence requirements, workspace errors or bugs.
fn write_error(writer: &mut ValueWriter<'_, '_>, error: &Error) -> Result<(), Error> {
    let tag = match error.kind {
        ErrorKind::Undefined { .. } => 0,
        // Tag 1 was the retired NoLimit error. Do not reuse it.
        ErrorKind::SingularMatrix => 2,
        ErrorKind::NotDiagonalizable => 3,
        ErrorKind::SolutionNotFound => 4,
        ErrorKind::IntegralNotFound => 5,
        ErrorKind::RewriteNotFound => 6,
        _ => return Err(crate::invalid("this error is not a finished result")),
    };
    writer.byte(tag);
    writer.text(&error.message);
    if let ErrorKind::Undefined { condition } = error.kind {
        writer.byte(u8::from(condition.is_some()));
        if let Some(condition) = condition {
            writer.expression(condition)?;
        }
    }
    Ok(())
}

fn read_error(reader: &mut ValueReader<'_>) -> Result<Error, Error> {
    let tag = reader.byte()?;
    let message = reader.text()?;
    let kind = match tag {
        0 => ErrorKind::Undefined {
            condition: match reader.byte()? {
                0 => None,
                1 => Some(reader.expression()?),
                _ => {
                    return Err(crate::invalid(
                        "an undefined result has an invalid condition marker",
                    ));
                }
            },
        },
        2 => ErrorKind::SingularMatrix,
        3 => ErrorKind::NotDiagonalizable,
        4 => ErrorKind::SolutionNotFound,
        5 => ErrorKind::IntegralNotFound,
        6 => ErrorKind::RewriteNotFound,
        _ => return Err(crate::invalid("a cache entry has an invalid error tag")),
    };
    Ok(Error::new(kind, message))
}
