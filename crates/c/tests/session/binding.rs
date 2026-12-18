//! Test-only instantiation of proposed session signatures.
use crate::{Context, Status, WorkspaceHandle, context, panics, raw, status};
use std::{ffi::c_char, sync::Arc};
use verin::{Ctx, Error, Expr, Value, Workspace};
use verin_session::{Session, settings};

fn restart(workspace: Option<&WorkspaceHandle>) -> Status {
    let Some(w) = workspace else {
        return status::USAGE_ERROR;
    };
    match panics::catch(|| {
        w.workspace
            .try_write()
            .is_ok_and(|mut g| g.restart().is_ok())
    }) {
        Ok(true) => status::OK,
        Ok(false) => status::USAGE_ERROR,
        Err(_) => status::INTERNAL_ERROR,
    }
}

unsafe fn session_value(
    ctx: *const Context,
    result: *mut *mut Value,
    body: impl FnOnce(&Ctx<'_>, &mut Session, &Arc<Workspace>) -> Result<Value, Error>,
) -> Status {
    // SAFETY: null or live objects and writable output per the C contract.
    unsafe {
        raw::clear(result, std::ptr::null_mut());
        context::session_call(raw::object(ctx), |ctx, s, w| {
            if result.is_null() {
                return Err(raw::invalid("result", "pass a writable output"));
            }
            let value = body(ctx, s, w)?;
            raw::write(result, raw::into_raw(value), "result")
        })
    }
}
#[allow(unused_variables)]
mod proposed {
    use super::*;
    include!("generated/services.rs");
}

unsafe fn evaluate(ctx: *const Context, e: Expr, result: *mut u64) -> Status {
    // SAFETY: null or live context and writable output per the C contract.
    unsafe {
        raw::clear(result, 0);
        context::session_call(raw::object(ctx), |ctx, s, _| {
            if result.is_null() {
                return Err(raw::invalid("result", "pass a writable output"));
            }
            raw::write(result, s.evaluate(ctx, e)?.to_bits(), "result")
        })
    }
}
