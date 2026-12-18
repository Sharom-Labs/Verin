//! Every read or write through a pointer the C caller passed happens here.
//!
//! The header states the contract these functions rely on: a pointer
//! argument is null or valid for its documented use (reads of `length`
//! bytes of text, reads of `count` handles, one write of a result), and an
//! object pointer (`verin_context*`, `verin_value*`, ...) is null or a live
//! object Verin returned and the caller has not freed. Null is always
//! detected and reported; a dangling pointer cannot be, which is why the
//! functions here are `unsafe` and the exports call them under that contract.

use std::ffi::{CStr, c_char};
use std::ptr;

use verin::{Error, ErrorKind};

use crate::live;

/// Text arguments whose length is this value are NUL-terminated
/// (`VERIN_NUL_TERMINATED` in the header).
pub const NUL_TERMINATED: usize = usize::MAX;

/// Bytes before each Verin-allocated buffer: its length, little-endian.
const PREFIX: usize = 8;

pub fn invalid(parameter: &str, message: impl Into<String>) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.to_owned(),
        },
        message,
    )
}

/// The object behind `pointer`, or `None` for null.
///
/// # Safety
///
/// `pointer` is null or points to a live `T` that no other thread is
/// mutating for `'a`.
pub unsafe fn object<'a, T>(pointer: *const T) -> Option<&'a T> {
    // SAFETY: null is handled by `as_ref`; otherwise the caller guarantees a
    // live, unaliased-for-writes `T`.
    unsafe { pointer.as_ref() }
}

/// Takes back ownership of an object made by [`into_raw`].
///
/// # Safety
///
/// `pointer` is null or came from [`into_raw`] for the same `T` and has
/// not been passed here before.
pub unsafe fn from_raw<T>(pointer: *mut T) -> Option<Box<T>> {
    if pointer.is_null() {
        return None;
    }
    live::released();
    // SAFETY: non-null, made by `Box::into_raw` in `into_raw`, and (by the
    // contract) not freed before.
    Some(unsafe { Box::from_raw(pointer) })
}

/// Hands an object to the C caller, who frees it with its `_free`
/// function.
pub fn into_raw<T>(object: T) -> *mut T {
    live::created();
    Box::into_raw(Box::new(object))
}

/// Text from C: `length` bytes of UTF-8 at `text`, or a NUL-terminated
/// string when `length` is [`NUL_TERMINATED`]. Null with length 0 is the
/// empty string.
///
/// # Safety
///
/// `text` is null or valid for reads of `length` bytes (or up to and
/// including a NUL byte, for [`NUL_TERMINATED`]) for `'a`.
pub unsafe fn text<'a>(
    text: *const c_char,
    length: usize,
    parameter: &str,
) -> Result<&'a str, Error> {
    let bytes: &[u8] = if text.is_null() {
        if length != 0 {
            return Err(invalid(
                parameter,
                format!("`{parameter}` is NULL but its length is not 0"),
            ));
        }
        &[]
    } else if length == NUL_TERMINATED {
        // SAFETY: non-null and, by the contract, NUL-terminated.
        unsafe { CStr::from_ptr(text) }.to_bytes()
    } else {
        // SAFETY: non-null and, by the contract, valid for `length` bytes.
        unsafe { std::slice::from_raw_parts(text.cast::<u8>(), length) }
    };
    std::str::from_utf8(bytes).map_err(|error| {
        invalid(
            parameter,
            format!("`{parameter}` is not valid UTF-8 ({error})"),
        )
    })
}

/// Like [`text`], but null means absent.
///
/// # Safety
///
/// As for [`text`].
#[allow(dead_code)] // until an operation declares this type
pub unsafe fn optional_text<'a>(
    pointer: *const c_char,
    length: usize,
    parameter: &str,
) -> Result<Option<&'a str>, Error> {
    if pointer.is_null() {
        return Ok(None);
    }
    // SAFETY: the caller's contract is `text`'s.
    unsafe { text(pointer, length, parameter) }.map(Some)
}

/// `count` items at `items` (null only when `count` is 0).
///
/// # Safety
///
/// `items` is null or valid for reads of `count` items for `'a`.
pub unsafe fn slice<'a, T>(
    items: *const T,
    count: usize,
    parameter: &str,
) -> Result<&'a [T], Error> {
    if count == 0 {
        return Ok(&[]);
    }
    if items.is_null() {
        return Err(invalid(
            parameter,
            format!("`{parameter}` is NULL but its count is {count}"),
        ));
    }
    // SAFETY: non-null and, by the contract, valid for `count` items.
    Ok(unsafe { std::slice::from_raw_parts(items, count) })
}

/// Writes a result. A null output pointer is a usage error.
///
/// # Safety
///
/// `output` is null or valid for one write of a `T`.
pub unsafe fn write<T>(output: *mut T, value: T, parameter: &str) -> Result<(), Error> {
    if output.is_null() {
        return Err(invalid(
            parameter,
            format!("`{parameter}` is NULL; pass where to write the result"),
        ));
    }
    // SAFETY: non-null and valid for a write, by the contract.
    unsafe { output.write(value) };
    Ok(())
}

/// Writes `value` if `output` is not null: outputs are cleared on entry,
/// so a failed call never leaves a stale result behind.
///
/// # Safety
///
/// As for [`write`].
pub unsafe fn clear<T>(output: *mut T, value: T) {
    if !output.is_null() {
        // SAFETY: non-null and valid for a write, by the contract.
        unsafe { output.write(value) };
    }
}

/// The `size` field that starts every options struct, or 0 for null
/// options (all defaults).
///
/// # Safety
///
/// `options` is null or points to an options struct whose first field,
/// `size`, is initialized.
pub unsafe fn options_size<T>(options: *const T) -> usize {
    if options.is_null() {
        return 0;
    }
    // SAFETY: non-null; every options struct starts with a `size_t`.
    unsafe { options.cast::<usize>().read() }
}

/// The field at `offset` of an options struct of `size` bytes, if the
/// caller's struct has it: a program built against an older header passes
/// a shorter struct, and its missing fields keep their defaults.
///
/// # Safety
///
/// `options` is non-null whenever `size` is nonzero, and valid for reads of
/// `size` bytes, with the field at `offset` initialized when covered.
pub unsafe fn field<O, T: Copy>(options: *const O, size: usize, offset: usize) -> Option<T> {
    if options.is_null() || offset + size_of::<T>() > size {
        return None;
    }
    // SAFETY: the field lies within the `size` bytes the caller vouches for;
    // `read_unaligned` needs no alignment.
    Some(unsafe {
        options
            .cast::<u8>()
            .add(offset)
            .cast::<T>()
            .read_unaligned()
    })
}

/// A Verin-allocated buffer holding `bytes` and a NUL byte after them,
/// freed with [`free_buffer`]. Its length is stored just before it.
pub fn buffer(bytes: &[u8]) -> *mut u8 {
    let mut stored = Vec::with_capacity(PREFIX + bytes.len() + 1);
    stored.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
    stored.extend_from_slice(bytes);
    stored.push(0);
    live::created();
    let base = Box::into_raw(stored.into_boxed_slice()).cast::<u8>();
    base.wrapping_add(PREFIX)
}

/// Frees a buffer made by [`buffer`]; null is ignored.
///
/// # Safety
///
/// `pointer` is null or came from [`buffer`] and has not been freed.
pub unsafe fn free_buffer(pointer: *mut u8) {
    if pointer.is_null() {
        return;
    }
    let base = pointer.wrapping_sub(PREFIX);
    // SAFETY: `buffer` wrote the length in the `PREFIX` bytes before
    // `pointer`, inside the same allocation.
    let length = u64::from_le_bytes(unsafe { base.cast::<[u8; PREFIX]>().read() }) as usize;
    let whole = ptr::slice_from_raw_parts_mut(base, PREFIX + length + 1);
    live::released();
    // SAFETY: `whole` is exactly the boxed slice `buffer` leaked.
    drop(unsafe { Box::from_raw(whole) });
}
