//! Engine panics (bugs in Cedar) become `InternalError` silently: the
//! panic hook keeps the message for the exception instead of printing it.
//! Panics outside engine calls go to the previous hook as before.

use std::any::Any;
use std::cell::{Cell, RefCell};
use std::panic::{self, AssertUnwindSafe, PanicHookInfo};
use std::sync::Once;

thread_local! {
    static INSIDE: Cell<bool> = const { Cell::new(false) };
    static MESSAGE: RefCell<Option<String>> = const { RefCell::new(None) };
}

/// Installs the hook once per process.
pub(crate) fn install() {
    static INSTALLED: Once = Once::new();
    INSTALLED.call_once(|| {
        let previous = panic::take_hook();
        panic::set_hook(Box::new(move |info| {
            if INSIDE.with(Cell::get) {
                MESSAGE.with(|message| *message.borrow_mut() = Some(describe(info)));
            } else {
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
pub(crate) fn catch<R>(body: impl FnOnce() -> R) -> Result<R, String> {
    let outer = INSIDE.with(|inside| inside.replace(true));
    let outcome = panic::catch_unwind(AssertUnwindSafe(body));
    INSIDE.with(|inside| inside.set(outer));
    outcome.map_err(|payload| {
        MESSAGE
            .with(|message| message.borrow_mut().take())
            .unwrap_or_else(|| payload_text(payload.as_ref()))
    })
}
