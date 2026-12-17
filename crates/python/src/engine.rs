//! The engine boundary: one `Run` per call, built from the settings in
//! effect, with the GIL released. Errors become Cedar exceptions, panics
//! become `InternalError`, and a Ctrl-C on the main thread becomes
//! `Cancelled`.

use std::sync::Arc;

use cedar::{
    CancelToken, Clock, Ctx, Error, ErrorKind, Expr, InterruptKind, Limits, Run, Settings,
    Workspace,
};
use pyo3::exceptions::PyKeyboardInterrupt;
use pyo3::prelude::*;

use crate::classes;
use crate::thread::{CachedRun, STATE, ThreadState};
use crate::{errors, interrupts, panics, settings};

/// A `Run` for one call: limits from the settings, a clock started now,
/// this thread's cancellation token, and the workspace's memory accounting.
fn run_for(settings: &Settings, workspace: &Workspace, cancel: CancelToken) -> Run {
    Run::new(
        Limits {
            time_limit: settings.time_limit,
            memory_limit: settings.memory_limit,
            memory_limit_engine: settings.memory_limit_engine,
        },
        Clock::system(),
        cancel,
        workspace.engine_memory().clone(),
        settings.threads,
    )
}

fn with_run<R>(
    state: &ThreadState,
    settings: Arc<Settings>,
    workspace: &Arc<Workspace>,
    body: impl FnOnce(Arc<Settings>, &Run) -> R,
) -> R {
    let main = state.main.get();
    if settings.time_limit.is_some() {
        let run = run_for(&settings, workspace, interrupts::token(main));
        return body(settings, &run);
    }
    let cell = &state.run;
    let matches = |cached: &CachedRun| {
        Arc::ptr_eq(&cached.settings, &settings)
            && std::ptr::eq(cached.workspace.as_ptr(), Arc::as_ptr(workspace))
    };
    let reusable = cell.borrow().as_ref().is_some_and(matches);
    if !reusable && let Ok(mut cached) = cell.try_borrow_mut() {
        *cached = Some(CachedRun {
            settings: settings.clone(),
            workspace: Arc::downgrade(workspace),
            run: run_for(&settings, workspace, interrupts::token(main)),
        });
    }
    match &*cell.borrow() {
        Some(cached) if matches(cached) => body(settings, &cached.run),
        _ => {
            let run = run_for(&settings, workspace, interrupts::token(main));
            body(settings, &run)
        }
    }
}

/// Runs `body` in `workspace` with the GIL released.
pub(crate) fn run<R, F>(py: Python<'_>, workspace: &Arc<Workspace>, body: F) -> PyResult<R>
where
    R: Send,
    F: for<'w> FnOnce(&Ctx<'w>) -> Result<R, Error> + Send,
{
    let settings = settings::current(py)?;
    let outcome = py.detach(move || {
        STATE.with(|state| {
            let main = state.main.get();
            interrupts::enter(main);
            let outcome = with_run(state, settings, workspace, |settings, run| {
                panics::catch(state, || workspace.run(settings, run, body))
            });
            interrupts::leave(main);
            outcome
        })
    });
    match outcome {
        Ok(Ok(value)) => Ok(value),
        Ok(Err(error)) => Err(failure(py, error, workspace)),
        Err(message) => Err(errors::internal(py, message)),
    }
}

/// Like [`run`] for a body that returns an expression: the result comes
/// back as a Python object of the right class.
pub(crate) fn run_expression<F>(
    py: Python<'_>,
    workspace: &Arc<Workspace>,
    body: F,
) -> PyResult<Py<PyAny>>
where
    F: for<'w> FnOnce(&Ctx<'w>) -> Result<Expr, Error> + Send,
{
    let (handle, kind) = run(py, workspace, move |ctx| {
        let e = body(ctx)?;
        Ok((e, classes::kind_of(ctx, e)?))
    })?;
    classes::wrap(py, workspace.clone(), handle, kind)
}

/// The exception for an engine error. A cancellation on the main thread
/// came from Ctrl-C: Python's handler is run now, so the interrupt is
/// reported once, as `Cancelled` (also a `KeyboardInterrupt`), unless the
/// handler raised something else.
fn failure(py: Python<'_>, error: Error, workspace: &Arc<Workspace>) -> PyErr {
    let cancelled = matches!(
        &error.kind,
        ErrorKind::LimitReached { interrupt, .. } if interrupt.kind == InterruptKind::Cancelled
    );
    if cancelled
        && interrupts::on_main_thread()
        && let Err(raised) = py.check_signals()
        && !raised.is_instance_of::<PyKeyboardInterrupt>(py)
    {
        return raised;
    }
    errors::to_python_in(py, error, workspace)
}
