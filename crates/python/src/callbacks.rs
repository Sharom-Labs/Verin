//! Python functions the engine calls: a `cost=` or a `method_custom=`.
//!
//! An engine error cannot carry a Python exception, and the engine may turn
//! an error of a trial into "no result". So the exception a callback raised
//! is kept here, the computation is cancelled, and the engine boundary
//! raises the kept exception in place of the cancellation.

use std::sync::{Arc, Mutex, PoisonError};

use pyo3::exceptions::PyKeyboardInterrupt;
use pyo3::prelude::*;
use verin::{Ctx, Error, Interrupt, InterruptKind};

use crate::classes::Described;
use crate::interrupts;
use crate::thread::{STATE, ThreadState};
use crate::workspaces::Workspace;

/// The first exception a callback of one engine call raised. Shared with
/// the callbacks, which may run on the engine's own threads.
#[derive(Clone, Default)]
pub(crate) struct Raised(Arc<Mutex<Option<PyErr>>>);

impl Raised {
    /// The one of the engine call in progress on this thread.
    fn current() -> Raised {
        STATE.with(|state| {
            let raised = state.raised.take().unwrap_or_default();
            state.raised.set(Some(raised.clone()));
            raised
        })
    }

    fn keep(&self, exception: PyErr) -> Error {
        self.0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .get_or_insert(exception);
        cancelled()
    }

    /// The exception to raise when the call has ended, if there is one. A
    /// plain `KeyboardInterrupt` is a Ctrl-C that Python delivered inside
    /// the callback, and is reported as every Ctrl-C is.
    pub(crate) fn into_exception(self, py: Python<'_>) -> Option<PyErr> {
        let exception = self
            .0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .take()?;
        Some(as_cancelled(py, exception))
    }
}

/// A plain `KeyboardInterrupt` as the cause of a `Cancelled`; any other
/// exception as it is.
pub(crate) fn as_cancelled(py: Python<'_>, exception: PyErr) -> PyErr {
    if !exception
        .get_type(py)
        .is(py.get_type::<PyKeyboardInterrupt>())
    {
        return exception;
    }
    let interrupt = crate::errors::to_python(py, cancelled());
    interrupt.set_cause(py, Some(exception));
    interrupt
}

fn cancelled() -> Error {
    Error::from(Interrupt {
        kind: InterruptKind::Cancelled,
    })
}

/// Runs `body` as one engine call with its own [`Raised`]: a callback may
/// itself call the engine.
pub(crate) fn scope<R>(state: &ThreadState, body: impl FnOnce() -> R) -> (R, Option<Raised>) {
    let outer = state.raised.take();
    let result = body();
    (result, state.raised.replace(outer))
}

/// `callable` as a function of an expression of `home`; `read` turns what
/// it returned into the engine's value.
pub(crate) fn function<T>(
    callable: Py<PyAny>,
    home: &Arc<Workspace>,
    read: impl Fn(&Ctx<'_>, &Bound<'_, PyAny>) -> PyResult<Result<T, Error>> + Send + Sync + 'static,
) -> impl Fn(&Ctx<'_>, verin::Expr) -> Result<T, Error> + Send + Sync + 'static {
    let workspace = home.clone();
    let raised = Raised::current();
    move |ctx, e| {
        let described = Described::of(ctx, e)?;
        verin::on_host_stack(|| {
            Python::attach(|py| {
                let answer = described
                    .wrap(py, workspace.clone())
                    .and_then(|e| callable.bind(py).call1((e,)))
                    .and_then(|output| read(ctx, &output));
                if let Err(exception) = interrupts::after_callback(py) {
                    return Err(raised.keep(exception));
                }
                answer.unwrap_or_else(|exception| Err(raised.keep(exception)))
            })
        })
    }
}
