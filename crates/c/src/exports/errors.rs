//! Reading a `verin_error`. Every accessor accepts null (and then returns
//! 0, null, or the empty answer), and every string it returns is owned by
//! the error: NUL-terminated, valid until the next call on its context.

use std::ffi::{CStr, c_char};

use crate::errors::ErrorRecord;
use crate::raw;
use crate::status::Status;

/// Writes a string's length (if asked) and returns its pointer.
///
/// # Safety
///
/// `length` is null or valid for one write.
unsafe fn string(text: Option<&CStr>, length: *mut usize) -> *const c_char {
    let (pointer, size) = text.map_or((std::ptr::null(), 0), |text| {
        (text.as_ptr(), text.to_bytes().len())
    });
    // SAFETY: `length` is null or writable, per the contract.
    unsafe { raw::clear(length, size) };
    pointer
}

/// The error's category: the status its call returned.
///
/// # Safety
///
/// `error` is null or an error from `verin_context_error` still valid.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_error_category(error: *const ErrorRecord) -> Status {
    // SAFETY: null or valid, per the contract.
    unsafe { raw::object(error) }.map_or(0, ErrorRecord::category)
}

/// The error's kind (`VERIN_ERROR_UNDEFINED`, ...); `kind / 100` is its
/// category.
///
/// # Safety
///
/// As for `verin_error_category`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_error_kind(error: *const ErrorRecord) -> i32 {
    // SAFETY: null or valid, per the contract.
    unsafe { raw::object(error) }.map_or(0, ErrorRecord::kind)
}

/// The kind's name, as in Python (`"Undefined"`): a static string.
///
/// # Safety
///
/// As for `verin_error_category`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_error_kind_name(error: *const ErrorRecord) -> *const c_char {
    // SAFETY: null or valid, per the contract.
    unsafe { raw::object(error) }.map_or(std::ptr::null(), |error| error.kind_name().as_ptr())
}

/// What went wrong and what to do next.
///
/// # Safety
///
/// As for `verin_error_category`; `length` is null or valid for one write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_error_message(
    error: *const ErrorRecord,
    length: *mut usize,
) -> *const c_char {
    // SAFETY: both pointers are null or valid, per the contract.
    unsafe {
        string(
            raw::object(error).map(|error| error.message.as_c_str()),
            length,
        )
    }
}

/// The name an `UnknownName` or `NameConflict` is about; null otherwise.
///
/// # Safety
///
/// As for `verin_error_message`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_error_name(
    error: *const ErrorRecord,
    length: *mut usize,
) -> *const c_char {
    // SAFETY: both pointers are null or valid, per the contract.
    unsafe {
        string(
            raw::object(error).and_then(|error| error.name.as_deref()),
            length,
        )
    }
}

/// The parameter an `InvalidArgument` is about; null otherwise.
///
/// # Safety
///
/// As for `verin_error_message`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_error_parameter(
    error: *const ErrorRecord,
    length: *mut usize,
) -> *const c_char {
    // SAFETY: both pointers are null or valid, per the contract.
    unsafe {
        string(
            raw::object(error).and_then(|error| error.parameter.as_deref()),
            length,
        )
    }
}

/// How many "did you mean" suggestions an `UnknownName` carries.
///
/// # Safety
///
/// As for `verin_error_category`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_error_suggestion_count(error: *const ErrorRecord) -> usize {
    // SAFETY: null or valid, per the contract.
    unsafe { raw::object(error) }.map_or(0, |error| error.suggestions.len())
}

/// Suggestion `index` (from 0), closest first; null past the end.
///
/// # Safety
///
/// As for `verin_error_message`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_error_suggestion(
    error: *const ErrorRecord,
    index: usize,
    length: *mut usize,
) -> *const c_char {
    // SAFETY: both pointers are null or valid, per the contract.
    unsafe {
        string(
            raw::object(error)
                .and_then(|error| error.suggestions.get(index))
                .map(|text| text.as_c_str()),
            length,
        )
    }
}

/// The failed condition of an `Undefined`, when known; 0 otherwise.
///
/// # Safety
///
/// As for `verin_error_category`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_error_condition(error: *const ErrorRecord) -> u64 {
    // SAFETY: null or valid, per the contract.
    unsafe { raw::object(error) }
        .and_then(ErrorRecord::condition)
        .map_or(0, |e| e.to_bits())
}

/// The claim a `ClaimRefuted` refutes; 0 otherwise.
///
/// # Safety
///
/// As for `verin_error_category`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_error_claim(error: *const ErrorRecord) -> u64 {
    // SAFETY: null or valid, per the contract.
    unsafe { raw::object(error) }
        .and_then(ErrorRecord::claim)
        .map_or(0, |e| e.to_bits())
}

/// The counterexample of a `ClaimRefuted`, if it has one; 0 otherwise.
///
/// # Safety
///
/// As for `verin_error_category`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_error_counterexample(error: *const ErrorRecord) -> u64 {
    // SAFETY: null or valid, per the contract.
    unsafe { raw::object(error) }
        .and_then(ErrorRecord::counterexample)
        .map_or(0, |e| e.to_bits())
}
