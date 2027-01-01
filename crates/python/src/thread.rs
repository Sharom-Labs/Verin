//! Per-thread binding state, in one thread-local: each thread-local access
//! is a function call on macOS, so the engine boundary reads this once per
//! call.

use std::cell::{Cell, RefCell};
use std::sync::{Arc, Weak};
use std::time::Instant;

use pyo3::{Py, PyAny};
use verin::{Run, Settings};

use crate::callbacks::Raised;
use crate::workspaces::Workspace;

/// The last run built on a thread and what it was built from.
pub(crate) struct CachedRun {
    pub(crate) settings: Arc<Settings>,
    /// Held weakly, so the allocation (and so the address) stays unique
    /// while cached, without keeping the workspace alive.
    pub(crate) workspace: Weak<Workspace>,
    pub(crate) run: Run,
}

pub(crate) struct ThreadState {
    /// Python's main thread: the one Ctrl-C interrupts.
    pub(crate) main: Cell<bool>,
    /// How many released engine calls of the main thread are in progress: a
    /// callback runs inside one and may start another.
    pub(crate) released: Cell<u32>,
    /// When the last call looked for signals that the watcher has not read.
    pub(crate) looked: Cell<Option<Instant>>,
    /// Where the callbacks of the engine call in progress keep an exception.
    pub(crate) raised: Cell<Option<Raised>>,
    /// One-shot sender used by the Python signal tests.
    pub(crate) test_interrupt: Cell<Option<Py<PyAny>>>,
    /// How many operator formulas given as Python callables are being
    /// called: one may declare another operator.
    pub(crate) formulas: Cell<u32>,
    /// Inside an engine call, where a panic becomes `InternalError`.
    pub(crate) inside_engine: Cell<bool>,
    /// The message of the last panic caught inside an engine call.
    pub(crate) panic_message: RefCell<Option<String>>,
    /// Reused while the settings and workspace are the same and there is
    /// no time limit (with one, the clock must start at each call). Saves
    /// building a run (three shared counters) on every call.
    pub(crate) run: RefCell<Option<CachedRun>>,
}

thread_local! {
    pub(crate) static STATE: ThreadState = const {
        ThreadState {
            main: Cell::new(false),
            released: Cell::new(0),
            looked: Cell::new(None),
            raised: Cell::new(None),
            test_interrupt: Cell::new(None),
            formulas: Cell::new(0),
            inside_engine: Cell::new(false),
            panic_message: RefCell::new(None),
            run: RefCell::new(None),
        }
    };
}
