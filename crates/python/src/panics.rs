//! Engine panics (bugs in Cedar) become `InternalError` silently: the
//! panic hook keeps the message for the exception instead of printing it.
//! Panics outside engine calls go to the previous hook as before.

use std::any::Any;
use std::panic::{self, AssertUnwindSafe, PanicHookInfo};
use std::sync::Once;

use crate::thread::{STATE, ThreadState};

/// Installs the hook once per process.
pub(crate) fn install() {
    static INSTALLED: Once = Once::new();
    INSTALLED.call_once(|| {
        let previous = panic::take_hook();
        panic::set_hook(Box::new(move |info| {
            let kept = STATE
                .try_with(|state| {
                    if state.inside_engine.get() {
                        *state.panic_message.borrow_mut() = Some(describe(info));
                        true
                    } else {
                        false
                    }
                })
                .unwrap_or(false);
            if !kept {
                previous(info);
            }
        }));
    });
}

fn describe(info: &PanicHookInfo<'_>) -> String {
    let payload = payload_text(info.payload());
    match info.location() {
        Some(location) => format!("{payload} (at {}:{})", location.file(), location.line()),
        None => payload,
    }
}

fn payload_text(payload: &(dyn Any + Send)) -> String {
    payload
        .downcast_ref::<&str>()
        .map(|text| text.to_string())
        .or_else(|| payload.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "unknown panic".to_string())
}

/// Runs `body`, catching a panic as its message (with its location).
pub(crate) fn catch<R>(state: &ThreadState, body: impl FnOnce() -> R) -> Result<R, String> {
    let outer = state.inside_engine.replace(true);
    let outcome = panic::catch_unwind(AssertUnwindSafe(body));
    state.inside_engine.set(outer);
    outcome.map_err(|payload| {
        state
            .panic_message
            .borrow_mut()
            .take()
            .unwrap_or_else(|| payload_text(payload.as_ref()))
    })
}
