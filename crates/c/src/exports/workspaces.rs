//! Workspaces and contexts: creating and freeing them, limits, and
//! cancellation.

use crate::context::{self, Context, WorkspaceHandle};
use crate::errors::ErrorRecord;
use crate::panics;
use crate::raw;
use crate::status::{self, Status};

/// Creates a workspace (with the process's disk cache attached). Free it
/// with `cedar_workspace_free`.
///
/// # Safety
///
/// `result` is null or valid for one write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn cedar_workspace_new(result: *mut *mut WorkspaceHandle) -> Status {
    // SAFETY: `result` is null or writable, per the contract.
    unsafe {
        raw::clear(result, std::ptr::null_mut());
        if result.is_null() {
            return status::USAGE_ERROR;
        }
        match panics::catch(WorkspaceHandle::new) {
            Ok(workspace) => {
                result.write(raw::into_raw(workspace));
                status::OK
            }
            Err(_) => status::INTERNAL_ERROR,
        }
    }
}

/// Releases the program's hold on a workspace; null is ignored. Contexts
/// still open on it keep it alive; once it is gone, its expression handles
/// are rejected as stale.
///
/// # Safety
///
/// `workspace` is null or a workspace from `cedar_workspace_new` not yet
/// freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn cedar_workspace_free(workspace: *mut WorkspaceHandle) {
    // SAFETY: as the contract states.
    drop(unsafe { raw::from_raw(workspace) });
}

/// Opens a context on a workspace: one thread's way into it. Free it with
/// `cedar_context_free`.
///
/// # Safety
///
/// `workspace` is null or a live workspace; `result` is null or valid for
/// one write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn cedar_context_new(
    workspace: *const WorkspaceHandle,
    result: *mut *mut Context,
) -> Status {
    // SAFETY: both pointers are null or valid, per the contract.
    unsafe {
        raw::clear(result, std::ptr::null_mut());
        let Some(workspace) = raw::object(workspace) else {
            return status::USAGE_ERROR;
        };
        if result.is_null() {
            return status::USAGE_ERROR;
        }
        result.write(raw::into_raw(Context::new(workspace.workspace.clone())));
        status::OK
    }
}

/// Closes a context; null is ignored. Its last error goes with it.
///
/// # Safety
///
/// `ctx` is null or a context from `cedar_context_new` not yet freed, with
/// no call running on it.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn cedar_context_free(ctx: *mut Context) {
    // SAFETY: as the contract states.
    drop(unsafe { raw::from_raw(ctx) });
}

/// The error of the last call on this context, or null if it succeeded.
/// Owned by the context: valid until the next call on it.
///
/// # Safety
///
/// `ctx` is null or a live context.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn cedar_context_error(ctx: *const Context) -> *const ErrorRecord {
    // SAFETY: null or live, per the contract.
    match unsafe { raw::object(ctx) } {
        Some(context) => context.error(),
        None => std::ptr::null(),
    }
}

/// Cancels the call running on this context, if one is: it stops at its
/// next check and returns `CEDAR_LIMIT_REACHED` with kind
/// `CEDAR_ERROR_CANCELLED`. Callable from any thread and from a signal
/// handler. Returns whether a call was running.
///
/// # Safety
///
/// `ctx` is null or a live context.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn cedar_context_cancel(ctx: *const Context) -> bool {
    // SAFETY: null or live, per the contract.
    unsafe { raw::object(ctx) }.is_some_and(Context::cancel)
}

/// Sets the time limit for each later call on this context, in seconds; 0
/// removes it. A call that reaches it returns `CEDAR_LIMIT_REACHED`.
///
/// # Safety
///
/// `ctx` is null or a live context.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn cedar_context_set_time_limit(ctx: *const Context, seconds: f64) -> Status {
    let Ok(limit) = context::time_limit(seconds) else {
        return status::USAGE_ERROR;
    };
    // SAFETY: null or live, per the contract.
    match unsafe { raw::object(ctx) } {
        Some(context) => context.update_settings(|settings| settings.time_limit = limit),
        None => status::USAGE_ERROR,
    }
}

/// Sets the limit on the whole process's memory, in bytes, sampled where
/// calls check for cancellation; 0 removes it.
///
/// # Safety
///
/// `ctx` is null or a live context.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn cedar_context_set_memory_limit(ctx: *const Context, bytes: u64) -> Status {
    // SAFETY: null or live, per the contract.
    match unsafe { raw::object(ctx) } {
        Some(context) => context
            .update_settings(|settings| settings.memory_limit = (bytes != 0).then_some(bytes)),
        None => status::USAGE_ERROR,
    }
}

/// Sets the limit on memory the engine allocates and tracks itself, in
/// bytes; 0 removes it.
///
/// # Safety
///
/// `ctx` is null or a live context.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn cedar_context_set_memory_limit_engine(
    ctx: *const Context,
    bytes: u64,
) -> Status {
    // SAFETY: null or live, per the contract.
    match unsafe { raw::object(ctx) } {
        Some(context) => context.update_settings(|settings| {
            settings.memory_limit_engine = (bytes != 0).then_some(bytes)
        }),
        None => status::USAGE_ERROR,
    }
}
