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

use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};
use std::sync::{Arc, LazyLock};

use cedar::CancelToken;
use pyo3::prelude::*;

use crate::thread::STATE;

/// Read by every main-thread run's token. True only between the watcher's
/// interrupt and the end of the call it interrupted, so a call that starts
/// later (or an attached fast path) never sees it set.
static FLAG: LazyLock<Arc<AtomicBool>> = LazyLock::new(|| Arc::new(AtomicBool::new(false)));

const IDLE: u8 = 0;
const RUNNING: u8 = 1;
const INTERRUPTED: u8 = 2;

/// The main thread's released engine call: idle, running, or interrupted.
static CALL: AtomicU8 = AtomicU8::new(IDLE);

/// Marks the calling thread as Python's main thread (the one Ctrl-C
/// interrupts). Called once by `cedar/_interrupts.py`.
#[pyfunction]
pub(crate) fn _mark_main_thread() {
    STATE.with(|state| state.main.set(true));
}

/// Cancels the main thread's engine call, if one is running. Called by the
/// watcher thread when SIGINT arrives.
#[pyfunction]
pub(crate) fn _interrupt() {
    if CALL
        .compare_exchange(RUNNING, INTERRUPTED, Ordering::SeqCst, Ordering::SeqCst)
        .is_ok()
    {
        FLAG.store(true, Ordering::SeqCst);
    }
}

pub(crate) fn on_main_thread() -> bool {
    STATE.with(|state| state.main.get())
}

/// The cancellation token for runs built on the main thread (`main`) or
/// another thread.
pub(crate) fn token(main: bool) -> CancelToken {
    if main {
        CancelToken::from_flag(FLAG.clone())
    } else {
        CancelToken::new()
    }
}

/// Starts a released engine call on the main thread (`main`).
#[inline]
pub(crate) fn enter(main: bool) {
    if main {
        CALL.store(RUNNING, Ordering::SeqCst);
    }
}

/// Ends a call started by [`enter`]. If it was interrupted, waits for the
/// watcher's store to the flag (it follows the state change at once) and
/// clears it.
#[inline]
pub(crate) fn leave(main: bool) {
    if main && CALL.swap(IDLE, Ordering::SeqCst) == INTERRUPTED {
        while !FLAG.load(Ordering::SeqCst) {
            std::hint::spin_loop();
        }
        FLAG.store(false, Ordering::SeqCst);
    }
}
