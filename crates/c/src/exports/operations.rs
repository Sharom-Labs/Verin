//! The generic entry point and the description of the declared operations,
//! from which another language can wrap every operation without a
//! per-operation binding.

use std::ffi::{CStr, c_char};

use verin::Value;

use crate::calls;
use crate::context::Context;
use crate::operations::{self, OperationInfo, ParameterInfo};
use crate::raw;
use crate::status::{self, Status};

/// Calls the declared operation `name` with `count` arguments in
/// declaration order; options left off the end take their defaults. The
/// result is a value, freed with `verin_value_free`.
///
/// # Safety
///
/// `ctx` is null or live; `name` is valid for `name_length` bytes (or
/// NUL-terminated); `arguments` is null or valid for `count` live values;
/// `result` is null or writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_operation_call(
    ctx: *const Context,
    name: *const c_char,
    name_length: usize,
    arguments: *const *const Value,
    count: usize,
    result: *mut *mut Value,
) -> Status {
    // SAFETY: the same pointers and an absent explicit budget.
    unsafe {
        verin_operation_call_budgeted(
            ctx,
            name,
            name_length,
            arguments,
            count,
            std::ptr::null(),
            result,
        )
    }
}

/// As [`verin_operation_call`], with explicit per-call caps.
///
/// # Safety
/// The call's pointers follow that contract; `budget` is null or readable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_operation_call_budgeted(
    ctx: *const Context,
    name: *const c_char,
    name_length: usize,
    arguments: *const *const Value,
    count: usize,
    budget: *const crate::CallBudget,
    result: *mut *mut Value,
) -> Status {
    // SAFETY: every pointer is null or valid for its use, per the contract.
    unsafe {
        calls::value(ctx, result, |ctx| {
            let name = raw::text(name, name_length, "name")?;
            let arguments = raw::slice(arguments, count, "arguments")?
                .iter()
                .enumerate()
                .map(|(index, &argument)| {
                    raw::object(argument).ok_or_else(|| {
                        raw::invalid("arguments", format!("argument {index} is NULL"))
                    })
                })
                .collect::<Result<Vec<&Value>, _>>()?;
            operations::call(ctx, name, &arguments, crate::CallBudget::read(budget)?)
        })
    }
}

/// How many operations are declared.
#[unsafe(no_mangle)]
pub extern "C" fn verin_declared_operation_count() -> usize {
    operations::all().len()
}

fn operation(index: usize) -> Option<&'static OperationInfo> {
    operations::all().get(index).copied()
}

fn parameter(operation_index: usize, index: usize) -> Option<&'static ParameterInfo> {
    operation(operation_index).and_then(|operation| operation.parameters.get(index))
}

/// A static string and (if asked) its length; null for nothing.
///
/// # Safety
///
/// `length` is null or writable.
unsafe fn static_text(text: Option<&'static CStr>, length: *mut usize) -> *const c_char {
    let (pointer, size) = text.map_or((std::ptr::null(), 0), |text| {
        (text.as_ptr(), text.to_bytes().len())
    });
    // SAFETY: null or writable, per the contract.
    unsafe { raw::clear(length, size) };
    pointer
}

/// The name of operation `index` (from 0, in declaration order): a static
/// string, or null past the end.
///
/// # Safety
///
/// `length` is null or writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_declared_operation_name(
    index: usize,
    length: *mut usize,
) -> *const c_char {
    // SAFETY: null or writable, per the contract.
    unsafe { static_text(operation(index).map(|operation| operation.name), length) }
}

/// The spelling of operation `index`'s result type (`"expression"`,
/// `"list[expression]"`): a static string, or null past the end.
///
/// # Safety
///
/// `length` is null or writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_declared_operation_result_type(
    index: usize,
    length: *mut usize,
) -> *const c_char {
    // SAFETY: null or writable, per the contract.
    unsafe { static_text(operation(index).map(|operation| operation.result), length) }
}

/// How many parameters operation `index` has (0 past the end).
#[unsafe(no_mangle)]
pub extern "C" fn verin_declared_operation_parameter_count(index: usize) -> usize {
    operation(index).map_or(0, |operation| operation.parameters.len())
}

/// The name of a parameter: a static string, or null past the end.
///
/// # Safety
///
/// `length` is null or writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_declared_operation_parameter_name(
    operation: usize,
    parameter: usize,
    length: *mut usize,
) -> *const c_char {
    // SAFETY: null or writable, per the contract.
    unsafe {
        static_text(
            self::parameter(operation, parameter).map(|info| info.name),
            length,
        )
    }
}

/// The spelling of a parameter's type: a static string, or null past the
/// end.
///
/// # Safety
///
/// `length` is null or writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_declared_operation_parameter_type(
    operation: usize,
    parameter: usize,
    length: *mut usize,
) -> *const c_char {
    // SAFETY: null or writable, per the contract.
    unsafe {
        static_text(
            self::parameter(operation, parameter).map(|info| info.kind),
            length,
        )
    }
}

/// A parameter's default as a new value (freed with `verin_value_free`),
/// or null in `result` for a required parameter. `VERIN_USAGE_ERROR` past
/// the end.
///
/// # Safety
///
/// `result` is null or writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn verin_declared_operation_parameter_default(
    operation: usize,
    parameter: usize,
    result: *mut *mut Value,
) -> Status {
    // SAFETY: null or writable, per the contract.
    unsafe {
        raw::clear(result, std::ptr::null_mut());
        let Some(info) = self::parameter(operation, parameter) else {
            return status::USAGE_ERROR;
        };
        if result.is_null() {
            return status::USAGE_ERROR;
        }
        if let Some(default) = info.default {
            result.write(raw::into_raw(default.value()));
        }
        status::OK
    }
}
