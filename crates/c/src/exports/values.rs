//! `verin_value`: making, reading, and freeing values. Values are plain
//! data owned by the program (expressions inside them are handles into
//! their workspace), so these functions need no context. A failed
//! constructor returns `VERIN_USAGE_ERROR` with no error object.

use std::ffi::c_char;

use verin::{Integer, Run, Value};

use crate::exports::text_buffer;
use crate::raw;
use crate::status::{self, Status};
use crate::values::{self, truth, truth_number};

/// # Safety
///
/// `result` is null or valid for one write.
unsafe fn give(value: Value, result: *mut *mut Value) -> Status {
    if result.is_null() {
        return status::USAGE_ERROR;
    }
    // SAFETY: non-null and writable, per the contract.
    unsafe { result.write(raw::into_raw(value)) };
    status::OK
}

/// A value holding an expression handle.
#[unsafe(no_mangle)]
pub extern "C" fn verin_value_new_expression(expression: u64) -> *mut Value {
    raw::into_raw(Value::Expr(verin::Expr::from_bits(expression)))
}

#[unsafe(no_mangle)]
pub extern "C" fn verin_value_new_bool(value: bool) -> *mut Value {
    raw::into_raw(Value::Bool(value))
}

/// A truth value; null for a number that is not `VERIN_FALSE`,
/// `VERIN_TRUE`, or `VERIN_UNKNOWN`.
#[unsafe(no_mangle)]
pub extern "C" fn verin_value_new_truth(value: i32) -> *mut Value {
    match truth(value, "value") {
        Ok(truth) => raw::into_raw(Value::Truth(truth)),
        Err(_) => std::ptr::null_mut(),
    }
}

/// An exact integer.
#[unsafe(no_mangle)]
pub extern "C" fn verin_value_new_integer(value: i64) -> *mut Value {
    raw::into_raw(Value::Integer(Integer::from_i64(value)))
}

/// An exact integer written in decimal, of any size.
///
/// # Safety
///
/// `text` is valid for `length` bytes (or NUL-terminated); `result` is null
/// or writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_value_new_integer_from_text(
    text: *const c_char,
    length: usize,
    result: *mut *mut Value,
) -> Status {
    // SAFETY: the pointers are null or valid, per the contract.
    unsafe {
        raw::clear(result, std::ptr::null_mut());
        let Ok(text) = raw::text(text, length, "text") else {
            return status::USAGE_ERROR;
        };
        match Integer::parse_decimal(text, &Run::unlimited()) {
            Ok(integer) => give(Value::Integer(integer), result),
            Err(_) => status::USAGE_ERROR,
        }
    }
}

/// Text (UTF-8), copied.
///
/// # Safety
///
/// As for `verin_value_new_integer_from_text`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_value_new_text(
    text: *const c_char,
    length: usize,
    result: *mut *mut Value,
) -> Status {
    // SAFETY: the pointers are null or valid, per the contract.
    unsafe {
        raw::clear(result, std::ptr::null_mut());
        match raw::text(text, length, "text") {
            Ok(text) => give(Value::Text(text.to_owned()), result),
            Err(_) => status::USAGE_ERROR,
        }
    }
}

/// No value: an absent optional argument.
#[unsafe(no_mangle)]
pub extern "C" fn verin_value_new_nothing() -> *mut Value {
    raw::into_raw(Value::Nothing)
}

// Check before cloning. A borrowed list may already be at the limit.
fn fits_in_list(value: &Value) -> bool {
    let Value::List(items) = value else {
        return true;
    };
    let mut agenda = vec![(items.as_slice(), 1usize)];
    while let Some((items, depth)) = agenda.pop() {
        if depth >= verin::MAX_CONTAINER_DEPTH {
            return false;
        }
        for item in items {
            if let Value::List(children) = item {
                agenda.push((children, depth + 1));
            }
        }
    }
    true
}

/// A list of copies of `items` (the program still frees its own).
///
/// # Safety
///
/// `items` is null or valid for `count` values, each live; `result` is
/// null or writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_value_new_list(
    items: *const *const Value,
    count: usize,
    result: *mut *mut Value,
) -> Status {
    // SAFETY: the pointers are null or valid, per the contract.
    unsafe {
        raw::clear(result, std::ptr::null_mut());
        let Ok(items) = raw::slice(items, count, "items") else {
            return status::USAGE_ERROR;
        };
        let mut copies = Vec::with_capacity(items.len());
        for &item in items {
            match raw::object(item) {
                Some(item) if fits_in_list(item) => copies.push(match item {
                    Value::List(_) => verin::on_engine_stack(|| item.clone()),
                    _ => item.clone(),
                }),
                _ => return status::USAGE_ERROR,
            }
        }
        give(Value::List(copies), result)
    }
}

/// Frees a value; null is ignored. Items borrowed from it with
/// `verin_value_list_item` go with it.
///
/// # Safety
///
/// `value` is null or a value Verin returned (not a borrowed list item),
/// not yet freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_value_free(value: *mut Value) {
    // SAFETY: as the contract states.
    let Some(value) = (unsafe { raw::from_raw(value) }) else {
        return;
    };
    // Do not recurse through Vec::drop on the C caller's stack.
    if let Value::List(mut items) = *value {
        while let Some(item) = items.pop() {
            if let Value::List(children) = item {
                items.extend(children);
            }
        }
    }
}

/// What the value holds: `VERIN_VALUE_EXPRESSION`, ...; 0 for null.
///
/// # Safety
///
/// `value` is null or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_value_kind(value: *const Value) -> i32 {
    // SAFETY: null or live, per the contract.
    unsafe { raw::object(value) }.map_or(0, values::kind)
}

/// Reads one kind of value; `VERIN_USAGE_ERROR` for another kind.
///
/// # Safety
///
/// `value` is null or live; `result` is null or writable.
unsafe fn read<T>(
    value: *const Value,
    result: *mut T,
    pick: impl FnOnce(&Value) -> Option<T>,
) -> Status {
    // SAFETY: the pointers are null or valid, per the contract.
    let Some(value) = (unsafe { raw::object(value) }) else {
        return status::USAGE_ERROR;
    };
    let Some(read) = pick(value) else {
        return status::USAGE_ERROR;
    };
    // SAFETY: `result` is null or writable, per the contract.
    match unsafe { raw::write(result, read, "result") } {
        Ok(()) => status::OK,
        Err(_) => status::USAGE_ERROR,
    }
}

/// The expression handle a value holds.
///
/// # Safety
///
/// `value` is null or live; `result` is null or writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_value_expression(value: *const Value, result: *mut u64) -> Status {
    // SAFETY: as the contract states.
    unsafe {
        read(value, result, |value| match value {
            Value::Expr(e) => Some(e.to_bits()),
            _ => None,
        })
    }
}

/// # Safety
///
/// As for `verin_value_expression`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_value_bool(value: *const Value, result: *mut bool) -> Status {
    // SAFETY: as the contract states.
    unsafe {
        read(value, result, |value| match value {
            Value::Bool(flag) => Some(*flag),
            _ => None,
        })
    }
}

/// # Safety
///
/// As for `verin_value_expression`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_value_truth(value: *const Value, result: *mut i32) -> Status {
    // SAFETY: as the contract states.
    unsafe {
        read(value, result, |value| match value {
            Value::Truth(truth) => Some(truth_number(*truth)),
            _ => None,
        })
    }
}

/// An integer value that fits in 64 bits (otherwise `VERIN_USAGE_ERROR`:
/// read it with `verin_value_text`).
///
/// # Safety
///
/// As for `verin_value_expression`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_value_integer(value: *const Value, result: *mut i64) -> Status {
    // SAFETY: as the contract states.
    unsafe {
        read(value, result, |value| match value {
            Value::Integer(integer) => integer.to_i64(),
            _ => None,
        })
    }
}

/// The text of a text value, or an integer value in decimal: a copy,
/// NUL-terminated, freed with `verin_text_free`.
///
/// # Safety
///
/// `value` is null or live; `result` and `length` are null or writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_value_text(
    value: *const Value,
    result: *mut *mut c_char,
    length: *mut usize,
) -> Status {
    // SAFETY: the pointers are null or valid, per the contract.
    unsafe {
        raw::clear(result, std::ptr::null_mut());
        raw::clear(length, 0);
        if result.is_null() {
            return status::USAGE_ERROR;
        }
        let text = match raw::object(value) {
            Some(Value::Text(text)) => text.clone(),
            Some(Value::Integer(integer)) => integer.to_decimal(),
            _ => return status::USAGE_ERROR,
        };
        let (pointer, size) = text_buffer(&text);
        result.write(pointer);
        raw::clear(length, size);
        status::OK
    }
}

/// The number of items in a list value; 0 for anything else.
///
/// # Safety
///
/// `value` is null or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_value_list_length(value: *const Value) -> usize {
    // SAFETY: null or live, per the contract.
    match unsafe { raw::object(value) } {
        Some(Value::List(items)) => items.len(),
        _ => 0,
    }
}

/// Item `index` (from 0) of a list value, borrowed: valid while the list
/// is, and never freed on its own. Null past the end or for a non-list.
///
/// # Safety
///
/// `value` is null or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_value_list_item(value: *const Value, index: usize) -> *const Value {
    // SAFETY: null or live, per the contract.
    match unsafe { raw::object(value) } {
        Some(Value::List(items)) => items
            .get(index)
            .map_or(std::ptr::null(), std::ptr::from_ref),
        _ => std::ptr::null(),
    }
}
