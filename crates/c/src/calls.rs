//! The shapes of an exported engine call, by result type: clear the
//! outputs, run the body through [`context::binding_call`], write the result. The
//! hand-written and the generated functions are one-line calls of these.

use std::ffi::c_char;

use verin::{Error, Expr, Resumable, Truth, Value};

use crate::context::{self, Context};
use crate::exports::text_buffer;
use crate::raw;
use crate::status::Status;
use crate::values::truth_number;

/// A call whose result is an expression handle.
///
/// # Safety
///
/// `ctx` is null or a live context; `result` is null or valid for a write;
/// whatever `body` reads through pointers is valid, per the header.
pub unsafe fn expression(
    ctx: *const Context,
    result: *mut u64,
    body: impl FnOnce(&Resumable<'_, '_>) -> Result<Expr, Error>,
) -> Status {
    // SAFETY: the pointers are null or valid, per the contract.
    unsafe {
        raw::clear(result, 0);
        context::binding_call(raw::object(ctx), |ctx| {
            let value = body(ctx)?;
            raw::write(result, value.to_bits(), "result")
        })
    }
}

/// A call whose result may be absent: 0 (`VERIN_NO_EXPRESSION`) if so.
///
/// # Safety
///
/// As for [`expression`].
#[allow(dead_code)] // until an operation declares this type
pub unsafe fn optional_expression(
    ctx: *const Context,
    result: *mut u64,
    body: impl FnOnce(&Resumable<'_, '_>) -> Result<Option<Expr>, Error>,
) -> Status {
    // SAFETY: the pointers are null or valid, per the contract.
    unsafe {
        raw::clear(result, 0);
        context::binding_call(raw::object(ctx), |ctx| {
            let value = body(ctx)?;
            raw::write(result, value.map_or(0, Expr::to_bits), "result")
        })
    }
}

/// A call whose result is a bool.
///
/// # Safety
///
/// As for [`expression`].
#[allow(dead_code)] // until an operation declares this type
pub unsafe fn bool(
    ctx: *const Context,
    result: *mut bool,
    body: impl FnOnce(&Resumable<'_, '_>) -> Result<bool, Error>,
) -> Status {
    // SAFETY: the pointers are null or valid, per the contract.
    unsafe {
        raw::clear(result, false);
        context::binding_call(raw::object(ctx), |ctx| {
            let value = body(ctx)?;
            raw::write(result, value, "result")
        })
    }
}

/// A call whose result is a truth value (`verin_truth`).
///
/// # Safety
///
/// As for [`expression`].
#[allow(dead_code)] // until an operation declares this type
pub unsafe fn truth(
    ctx: *const Context,
    result: *mut i32,
    body: impl FnOnce(&Resumable<'_, '_>) -> Result<Truth, Error>,
) -> Status {
    // SAFETY: the pointers are null or valid, per the contract.
    unsafe {
        raw::clear(result, truth_number(Truth::Unknown));
        context::binding_call(raw::object(ctx), |ctx| {
            let value = body(ctx)?;
            if let Truth::UnknownWith(expression) = value {
                return Err(verin::incomplete_error(ctx, expression)?);
            }
            raw::write(result, truth_number(value), "result")
        })
    }
}

/// A call whose result is text: Verin-allocated, NUL-terminated, freed
/// with `verin_text_free`; `length` (optional) receives its byte length.
///
/// # Safety
///
/// As for [`expression`]; `length` is null or valid for a write.
pub unsafe fn text(
    ctx: *const Context,
    result: *mut *mut c_char,
    length: *mut usize,
    body: impl FnOnce(&Resumable<'_, '_>) -> Result<String, Error>,
) -> Status {
    // SAFETY: the pointers are null or valid, per the contract.
    unsafe {
        raw::clear(result, std::ptr::null_mut());
        raw::clear(length, 0);
        context::binding_call(raw::object(ctx), |ctx| {
            if result.is_null() {
                return raw::write(result, std::ptr::null_mut(), "result");
            }
            let value = body(ctx)?;
            let (pointer, size) = text_buffer(&value);
            raw::clear(length, size);
            raw::write(result, pointer, "result")
        })
    }
}

/// A call whose result is a `verin_value`, freed with `verin_value_free`.
///
/// # Safety
///
/// As for [`expression`].
pub unsafe fn value(
    ctx: *const Context,
    result: *mut *mut Value,
    body: impl FnOnce(&Resumable<'_, '_>) -> Result<Value, Error>,
) -> Status {
    // SAFETY: the pointers are null or valid, per the contract.
    unsafe {
        raw::clear(result, std::ptr::null_mut());
        context::binding_call(raw::object(ctx), |ctx| {
            if result.is_null() {
                return raw::write(result, std::ptr::null_mut(), "result");
            }
            let value = body(ctx)?;
            raw::write(result, raw::into_raw(value), "result")
        })
    }
}

/// A call with no result.
///
/// # Safety
///
/// `ctx` is null or a live context; whatever `body` reads is valid.
pub unsafe fn nothing(
    ctx: *const Context,
    body: impl FnOnce(&Resumable<'_, '_>) -> Result<(), Error>,
) -> Status {
    // SAFETY: null or live, per the contract.
    context::binding_call(unsafe { raw::object(ctx) }, body)
}
