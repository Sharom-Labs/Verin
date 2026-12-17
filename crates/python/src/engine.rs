//! The engine boundary: one `Run` per call, built from the settings in
//! effect, with the GIL released. Errors become Cedar exceptions, panics
//! become `InternalError`, and a Ctrl-C on the main thread becomes
//! `Cancelled`.

use std::sync::Arc;

use cedar::{
    CancelToken, Clock, Ctx, Error, ErrorKind, Expr, InterruptKind, Limits, NodeKind, Run,
    Settings, Workspace,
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

type Outcome<R> = Result<Result<R, Error>, String>;

/// The call itself, on this thread: a run for the settings, the body, and
/// a panic caught as its message.
fn enter<R, F>(
    state: &ThreadState,
    settings: Arc<Settings>,
    workspace: &Arc<Workspace>,
    body: F,
) -> Outcome<R>
where
    F: for<'w> FnOnce(&Ctx<'w>) -> Result<R, Error>,
{
    with_run(state, settings, workspace, |settings, run| {
        panics::catch(state, || workspace.run(settings, run, body))
    })
}

/// Runs `body` in `workspace` with the GIL released, so other Python
/// threads run meanwhile and Ctrl-C reaches it (see [`interrupts`]).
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
            let outcome = enter(state, settings, workspace, body);
            interrupts::leave(main);
            outcome
        })
    });
    finish(py, outcome, workspace)
}

/// Like [`run`], but keeps the GIL: for the fixed operator fast paths,
/// where releasing and retaking the GIL (about 600 instructions) would cost
/// more than the construction itself. Other Python threads wait while the
/// call runs, as they do for any operation in pure-Python libraries, and a
/// Ctrl-C is seen when it returns.
pub(crate) fn run_attached<R, F>(py: Python<'_>, workspace: &Arc<Workspace>, body: F) -> PyResult<R>
where
    F: for<'w> FnOnce(&Ctx<'w>) -> Result<R, Error>,
{
    let settings = settings::current(py)?;
    let outcome = STATE.with(|state| enter(state, settings, workspace, body));
    finish(py, outcome, workspace)
}

fn finish<R>(py: Python<'_>, outcome: Outcome<R>, workspace: &Arc<Workspace>) -> PyResult<R> {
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
    let described = run(py, workspace, move |ctx| {
        classes::Described::of(ctx, body(ctx)?)
    })?;
    described.wrap(py, workspace.clone())
}

/// [`run_expression`] with the GIL kept, as [`run_attached`].
pub(crate) fn run_expression_attached<F>(
    py: Python<'_>,
    workspace: &Arc<Workspace>,
    body: F,
) -> PyResult<Py<PyAny>>
where
    F: for<'w> FnOnce(&Ctx<'w>) -> Result<Expr, Error>,
{
    let described = run_attached(py, workspace, move |ctx| {
        classes::Described::of(ctx, body(ctx)?)
    })?;
    described.wrap(py, workspace.clone())
}

/// [`run_expression_attached`] for a body that constructs its result and
/// so knows its node kind: no node read to choose the class.
pub(crate) fn run_constructed_attached<F>(
    py: Python<'_>,
    workspace: &Arc<Workspace>,
    body: F,
) -> PyResult<Py<PyAny>>
where
    F: for<'w> FnOnce(&Ctx<'w>) -> Result<(Expr, NodeKind), Error>,
{
    let described = run_attached(py, workspace, move |ctx| {
        classes::Described::with_kind(ctx, body(ctx)?)
    })?;
    described.wrap(py, workspace.clone())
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
