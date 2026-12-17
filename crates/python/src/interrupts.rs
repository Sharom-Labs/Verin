//! Ctrl-C during an engine call.
//!
//! Python runs signal handlers only on the main thread, between bytecodes,
//! so while the main thread is inside the engine (with the GIL released) a
//! SIGINT would wait for the call to finish. `cedar/_interrupts.py` listens
//! on Python's signal wakeup file descriptor from a watcher thread, which
//! can run while the main thread computes, and calls [`interrupt`]. That
//! sets a flag every main-thread run's cancellation token reads, so the
//! engine stops at its next check. Python's own handler still runs when
//! the call returns; [`crate::engine`] turns the pair into one `Cancelled`
//! (which is also a `KeyboardInterrupt`).

use std::cell::Cell;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, LazyLock};

use cedar::CancelToken;
use pyo3::prelude::*;

/// Read by every main-thread run's token; cleared at the start of each call.
static FLAG: LazyLock<Arc<AtomicBool>> = LazyLock::new(|| Arc::new(AtomicBool::new(false)));

/// Whether the main thread is inside an engine call now.
static ACTIVE: AtomicBool = AtomicBool::new(false);

thread_local! {
    static MAIN: Cell<bool> = const { Cell::new(false) };
}

/// Marks the calling thread as Python's main thread (the one Ctrl-C
/// interrupts). Called once by `cedar/_interrupts.py`.
#[pyfunction]
pub(crate) fn _mark_main_thread() {
    MAIN.with(|main| main.set(true));
}

/// Cancels the main thread's engine call, if one is running. Called by the
/// watcher thread when SIGINT arrives.
#[pyfunction]
pub(crate) fn _interrupt() {
    if ACTIVE.load(Ordering::SeqCst) {
        FLAG.store(true, Ordering::SeqCst);
    }
}

pub(crate) fn on_main_thread() -> bool {
    MAIN.with(Cell::get)
}

/// The cancellation token for runs built on this thread.
pub(crate) fn token() -> CancelToken {
    if on_main_thread() {
        CancelToken::from_flag(FLAG.clone())
    } else {
        CancelToken::new()
    }
}

/// Marks a main-thread engine call as running until dropped.
pub(crate) struct Active {
    main: bool,
}

/// Starts an engine call: on the main thread, clears any interrupt left
/// from before (it was delivered by Python already) and arms the watcher.
pub(crate) fn enter() -> Active {
    let main = on_main_thread();
    if main {
        FLAG.store(false, Ordering::SeqCst);
        ACTIVE.store(true, Ordering::SeqCst);
    }
    Active { main }
}

impl Drop for Active {
    fn drop(&mut self) {
        if self.main {
            ACTIVE.store(false, Ordering::SeqCst);
        }
    }
}
