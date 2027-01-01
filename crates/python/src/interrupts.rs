//! Ctrl-C during an engine call.
//!
//! Python runs signal handlers only on the main thread, between bytecodes,
//! so while the main thread is inside the engine (with the GIL released) a
//! SIGINT would wait for the call to finish. `verin/_interrupts.py` listens
//! on Python's signal wakeup file descriptor from a watcher thread, which
//! can run while the main thread computes, and calls [`_read_signals`]. That
//! sets a flag every main-thread run's cancellation token reads, so the
//! engine stops at its next check. Python's own handler still runs when
//! the call returns; [`crate::engine`] turns the pair into one `Cancelled`
//! (which is also a `KeyboardInterrupt`).
//!
//! The watcher needs the GIL, so Python may have handled a signal, and the
//! main thread may have begun another call, before the watcher gets to it.
//! That call must not be stopped by a Ctrl-C from before it. So the main
//! thread reads the descriptor too: before a call ([`enter`]) and after a
//! callback ([`after_callback`]). Whoever reads a signal also acts on it, and
//! both happen with the GIL held, so no signal is ever in between.

use std::io::Read;
#[cfg(windows)]
use std::net::{TcpListener, TcpStream as Stream};
#[cfg(unix)]
use std::os::fd::AsRawFd;
#[cfg(unix)]
use std::os::unix::net::UnixStream as Stream;
#[cfg(windows)]
use std::os::windows::io::AsRawSocket;
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};
use std::sync::{Arc, LazyLock, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

use pyo3::exceptions::PyRuntimeError;
use pyo3::prelude::*;
use pyo3::types::PyBytes;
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

/// The descriptor that Python writes signals to, and who else wants them.
struct Wakeup {
    reader: Stream,
    /// Kept open; Python writes to its descriptor.
    _writer: Stream,
    forward: Option<Py<PyAny>>,
}

/// Locked only with the GIL held, so it is free whenever a thread forks.
static WAKEUP: Mutex<Option<Wakeup>> = Mutex::new(None);

fn wakeup() -> MutexGuard<'static, Option<Wakeup>> {
    WAKEUP.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Opens the descriptor: the numbers of its reading and its writing end.
/// `forward` is called with all bytes that are read.
#[pyfunction]
#[pyo3(signature = (forward))]
pub(crate) fn _open_wakeup(forward: Option<Py<PyAny>>) -> PyResult<(u64, u64)> {
    let (reader, writer) = pair()?;
    reader.set_nonblocking(true)?;
    writer.set_nonblocking(true)?;
    let numbers = (number(&reader), number(&writer));
    *wakeup() = Some(Wakeup {
        reader,
        _writer: writer,
        forward,
    });
    Ok(numbers)
}

/// Closes both ends. Nothing must write to the descriptor any more.
#[pyfunction]
pub(crate) fn _close_wakeup() {
    *wakeup() = None;
}

#[cfg(unix)]
fn pair() -> std::io::Result<(Stream, Stream)> {
    Stream::pair()
}

#[cfg(unix)]
fn number(stream: &Stream) -> u64 {
    u64::try_from(stream.as_raw_fd()).expect("an open descriptor is not negative")
}

#[cfg(windows)]
fn pair() -> std::io::Result<(Stream, Stream)> {
    let listener = TcpListener::bind(("127.0.0.1", 0))?;
    let writer = Stream::connect(listener.local_addr()?)?;
    loop {
        let (reader, from) = listener.accept()?;
        // Another program may have connected first.
        if from == writer.local_addr()? {
            writer.set_nodelay(true)?;
            return Ok((reader, writer));
        }
    }
}

#[cfg(windows)]
fn number(stream: &Stream) -> u64 {
    stream.as_raw_socket()
}

/// Reads the signals that have arrived and acts on them: a Ctrl-C stops the
/// main thread's engine call if one is running. Whether there was a Ctrl-C.
/// The watcher calls this when there is something to read.
#[pyfunction]
pub(crate) fn _read_signals(py: Python<'_>) -> PyResult<bool> {
    let mut received = Vec::new();
    let forward = {
        let mut wakeup = wakeup();
        let Some(wakeup) = wakeup.as_mut() else {
            return Ok(false);
        };
        let mut buffer = [0; 64];
        // Anything but bytes means that nothing is there now.
        while let Ok(count @ 1..) = wakeup.reader.read(&mut buffer) {
            received.extend_from_slice(&buffer[..count]);
        }
        if received.is_empty() {
            return Ok(false);
        }
        wakeup.forward.as_ref().map(|forward| forward.clone_ref(py))
    };
    let interrupt = received.contains(&SIGINT);
    if interrupt {
        self::interrupt();
    }
    if let Some(forward) = forward {
        forward.call1(py, (PyBytes::new(py, &received),))?;
    }
    Ok(interrupt)
}

/// The number of Ctrl-C's signal, the same on all systems.
const SIGINT: u8 = 2;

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

/// Cancels the main thread's engine call, if one is running.
fn interrupt() {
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

/// The time between two looks for unread signals at the start of a call, at
/// least: one costs about a third of a microsecond, much for a short call.
/// Only a call so soon after another one can be stopped by a Ctrl-C that
/// Python handled between the two.
const LOOK_INTERVAL: Duration = Duration::from_micros(20);

/// Starts an engine call on this thread, before it releases the GIL. A call
/// made by a callback of another one belongs to that one: an interrupt of
/// either stops both. If Ctrl-C was pressed already and Python has not
/// handled it, that happens here, and its exception ends the call.
#[inline]
pub(crate) fn enter(py: Python<'_>, state: &ThreadState) -> PyResult<()> {
    if state.main.get() {
        let released = state.released.get();
        if released == 0 {
            let now = Instant::now();
            let looked = state.looked.get();
            if looked.is_none_or(|looked| now.duration_since(looked) >= LOOK_INTERVAL) {
                state.looked.set(Some(now));
                if _read_signals(py)? {
                    handle(py)?;
                }
            }
            CALL.store(RUNNING, Ordering::SeqCst);
        }
        state.released.set(released + 1);
    }
    Ok(())
}

/// After a call that has a result. A Ctrl-C that came too late to stop it is
/// handled here, as Python would do at once after the return. So it is known
/// that there was one, and the next call looks for it.
#[inline]
pub(crate) fn ended(py: Python<'_>) -> PyResult<()> {
    py.check_signals().inspect_err(|_| {
        STATE.with(|state| state.looked.set(None));
    })
}

/// Lets Python handle the signals that it has not handled yet.
#[cold]
fn handle(py: Python<'_>) -> PyResult<()> {
    py.check_signals()
        .map_err(|raised| crate::callbacks::as_cancelled(py, raised))
}

/// After a callback on this thread. Python may have handled a Ctrl-C inside
/// it that the watcher has not seen: it belongs to the call in progress, not
/// to the next one.
pub(crate) fn after_callback(py: Python<'_>) -> PyResult<()> {
    if on_main_thread() {
        _read_signals(py)?;
    }
    Ok(())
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
        // Where there was one Ctrl-C there may be another: look at once.
        state.looked.set(None);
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
