//! Serialized values: the `VALU` format, version 1.
//!
//! After the 16-byte header every Cedar format shares (docs/design/formats.md),
//! a value body (`cedar_checking::format::ValueWriter`): the expression
//! table, then exactly one value, encoded as in `STEP`. Expressions are
//! written by structure and names, never handles, so the bytes mean the same
//! in any workspace and process, and the same value always gives the same
//! bytes. Pending values and fresh symbols cannot be written (version 1).

use cedar::Value;
use cedar_checking::format::{ValueReader, ValueWriter, body, header};

use crate::calls;
use crate::context::Context;
use crate::raw;
use crate::status::Status;

pub const VALUE_TAG: [u8; 4] = *b"VALU";
pub const VALUE_VERSION: u32 = 1;

/// Writes `value` as bytes: Cedar-allocated, freed with `cedar_bytes_free`.
///
/// # Safety
///
/// `ctx` and `value` are null or live; `bytes` and `length` are null or
/// writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn cedar_value_serialize(
    ctx: *const Context,
    value: *const Value,
    bytes: *mut *mut u8,
    length: *mut usize,
) -> Status {
    // SAFETY: every pointer is null or valid for its use, per the contract.
    unsafe {
        raw::clear(bytes, std::ptr::null_mut());
        raw::clear(length, 0);
        calls::nothing(ctx, |ctx| {
            let value =
                raw::object(value).ok_or_else(|| raw::invalid("value", "`value` is NULL"))?;
            if bytes.is_null() {
                return raw::write(bytes, std::ptr::null_mut(), "bytes");
            }
            let mut writer = ValueWriter::new(ctx);
            writer.value(value)?;
            let mut encoded = header(VALUE_TAG, VALUE_VERSION);
            encoded.extend_from_slice(&writer.finish());
            raw::clear(length, encoded.len());
            raw::write(bytes, raw::buffer(&encoded), "bytes")
        })
    }
}

/// Reads bytes written by `cedar_value_serialize` into the context's
/// workspace (symbols are made again by name, so a symbol defined
/// differently there is a `NameConflict`). Other formats, versions, and
/// damaged bytes are `InvalidArgument`.
///
/// # Safety
///
/// `ctx` is null or live; `bytes` is null or valid for `length` bytes;
/// `result` is null or writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn cedar_value_deserialize(
    ctx: *const Context,
    bytes: *const u8,
    length: usize,
    result: *mut *mut Value,
) -> Status {
    // SAFETY: every pointer is null or valid for its use, per the contract.
    unsafe {
        calls::value(ctx, result, |ctx| {
            let bytes = raw::slice(bytes, length, "bytes")?;
            let mut reader = ValueReader::new(ctx, body(bytes, VALUE_TAG, VALUE_VERSION)?)?;
            let value = reader.value(ctx)?;
            reader.finish()?;
            Ok(value)
        })
    }
}
