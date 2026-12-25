//! Ctrl-C during an engine call.
//!
//! Python runs signal handlers only on the main thread, between bytecodes,
//! so while the main thread is inside the engine (with the GIL released) a
//! SIGINT would wait for the call to finish. `verin/_interrupts.py` listens
//! on Python's signal wakeup file descriptor from a watcher thread, which
//! can run while the main thread computes, and calls [`interrupt`]. That
//! sets a flag every main-thread run's cancellation token reads, so the
//! engine stops at its next check. Python's own handler still runs when
//! the call returns; [`crate::engine`] turns the pair into one `Cancelled`
//! (which is also a `KeyboardInterrupt`).

use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};
use std::sync::{Arc, LazyLock};
use std::time::{Duration, Instant};

use pyo3::exceptions::PyRuntimeError;
use pyo3::prelude::*;
use verin::CancelToken;

use crate::thread::{STATE, ThreadState};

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
/// interrupts). Called once by `verin/_interrupts.py`.
#[pyfunction]
pub(crate) fn _mark_main_thread() {
    STATE.with(|state| {
        if !state.main.replace(true) {
            // Package initialization can have already built a run with an
            // independent token. Its replacement must read the watcher flag.
            state.run.take();
        }
    });
}

/// Discard cancellation state belonging to threads that did not survive a fork.
#[pyfunction]
pub(crate) fn _reset_interrupt_after_fork() {
    FLAG.store(false, Ordering::SeqCst);
    let released = STATE.with(|state| state.released.get());
    CALL.store(if released == 0 { IDLE } else { RUNNING }, Ordering::SeqCst);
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

/// Starts a released engine call on this thread. A call made by a callback
/// of another one belongs to that one: an interrupt of either stops both.
#[inline]
pub(crate) fn enter(state: &ThreadState) {
    if state.main.get() {
        let released = state.released.get();
        state.released.set(released + 1);
        if released == 0 {
            CALL.store(RUNNING, Ordering::SeqCst);
        }
    }
}

/// Ends a call started by [`enter`]. If the outermost one was interrupted,
/// waits for the watcher's store to the flag (it follows the state change
/// at once) and clears it.
#[inline]
pub(crate) fn leave(state: &ThreadState) {
    if !state.main.get() {
        return;
    }
    // Zero only if the thread was marked as main inside a call.
    let released = state.released.get().saturating_sub(1);
    state.released.set(released);
    if released == 0 && CALL.swap(IDLE, Ordering::SeqCst) == INTERRUPTED {
        while !FLAG.load(Ordering::SeqCst) {
            std::hint::spin_loop();
        }
        FLAG.store(false, Ordering::SeqCst);
    }
}

/// Test-only rendezvous: run a signal sender once the next released engine
/// call on this thread is active. `None` clears an unused sender.
#[pyfunction]
pub(crate) fn _set_test_interrupt(sender: Option<Py<PyAny>>) -> PyResult<()> {
    STATE.with(|state| {
        if !state.main.get() {
            return Err(PyRuntimeError::new_err(
                "the interrupt test needs the main thread",
            ));
        }
        state.test_interrupt.set(sender);
        Ok(())
    })
}

/// Called with the GIL released and CALL set to RUNNING. Only the other
/// thread runs Python bytecode, so a pending SIGINT cannot escape into the
/// calling test before the engine observes it. Leave delivery to the real
/// signal watcher; the hook never sets the cancellation flag itself.
#[cold]
pub(crate) fn send_test_interrupt(sender: Py<PyAny>) -> PyResult<()> {
    std::thread::spawn(move || Python::attach(|py| sender.call0(py).map(|_| ())))
        .join()
        .map_err(|_| PyRuntimeError::new_err("the interrupt test sender panicked"))??;
    let deadline = Instant::now() + Duration::from_secs(2);
    while !FLAG.load(Ordering::SeqCst) {
        if Instant::now() >= deadline {
            return Err(PyRuntimeError::new_err(
                "the watcher did not deliver the test interrupt",
            ));
        }
        std::thread::sleep(Duration::from_millis(1));
    }
    Ok(())
}
