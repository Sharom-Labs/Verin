//! The engine boundary: one `Run` per call, built from the settings in
//! effect, with the GIL released. Errors become Verin exceptions, panics
//! become `InternalError`, and a Ctrl-C on the main thread becomes
//! `Cancelled`.

use std::cell::Ref;
use std::sync::Arc;

use pyo3::exceptions::PyKeyboardInterrupt;
use pyo3::prelude::*;
use verin::{
    CancelToken, Clock, Ctx, Error, ErrorKind, Expr, InterruptKind, Limits, NodeKind, Run, Settings,
};

use crate::classes;
use crate::thread::{CachedRun, STATE, ThreadState};
use crate::workspaces::Workspace;
use crate::{callbacks, errors, interrupts, panics, settings};

/// A `Run` for one call: limits from the settings, a clock started now,
/// this thread's cancellation token, and the workspace's memory accounting.
fn run_for(settings: &Settings, workspace: &verin::Workspace, cancel: CancelToken) -> Run {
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
    let cached = match settings.time_limit {
        None => cached_run(state, &settings, workspace),
        Some(_) => None,
    };
    let built;
    let run = match &cached {
        Some(run) => run,
        None => {
            built = run_for(
                &settings,
                &workspace.read(),
                interrupts::token(state.main.get()),
            );
            &built
        }
    };
    body(settings, run)
}

/// This thread's cached run, if it was built from `settings` for
/// `workspace` (rebuilt if not, unless a call further up is using it).
#[inline]
fn cached_run<'s>(
    state: &'s ThreadState,
    settings: &Arc<Settings>,
    workspace: &Arc<Workspace>,
) -> Option<Ref<'s, Run>> {
    let matches = |cached: &Option<CachedRun>| {
        cached.as_ref().is_some_and(|cached| {
            Arc::ptr_eq(&cached.settings, settings)
                && std::ptr::eq(cached.workspace.as_ptr(), Arc::as_ptr(workspace))
        })
    };
    if let Ok(cached) = state.run.try_borrow()
        && matches(&cached)
    {
        return Ref::filter_map(cached, |cached| cached.as_ref().map(|c| &c.run)).ok();
    }
    rebuild_run(state, settings, workspace);
    let cached = state.run.try_borrow().ok()?;
    if !matches(&cached) {
        return None;
    }
    Ref::filter_map(cached, |cached| cached.as_ref().map(|c| &c.run)).ok()
}

#[cold]
#[inline(never)]
fn rebuild_run(state: &ThreadState, settings: &Arc<Settings>, workspace: &Arc<Workspace>) {
    if let Ok(mut cached) = state.run.try_borrow_mut() {
        *cached = Some(CachedRun {
            settings: settings.clone(),
            workspace: Arc::downgrade(workspace),
            run: run_for(
                settings,
                &workspace.read(),
                interrupts::token(state.main.get()),
            ),
        });
    }
}

/// Why an engine call failed: boxed, so a call's outcome stays a few words
/// as it passes up through the boundary's layers (an inline `Error` made
/// every layer move about 80 bytes).
enum Failure {
    Error(Error),
    Panic(String),
}

type Outcome<R> = Result<R, Box<Failure>>;

#[cold]
#[inline(never)]
fn failed(error: Error) -> Box<Failure> {
    Box::new(Failure::Error(error))
}

#[cold]
#[inline(never)]
fn panicked(message: String) -> Box<Failure> {
    Box::new(Failure::Panic(message))
}

/// The call itself, on this thread: a run for the settings, the body, and
/// a panic caught as its message.
fn enter<R, F>(
    state: &ThreadState,
    active: settings::Active,
    workspace: &Arc<Workspace>,
    body: F,
) -> Outcome<R>
where
    F: for<'w> FnOnce(&Ctx<'w>) -> Result<R, Error>,
{
    with_run(state, active.settings, workspace, |settings, run| {
        let caught = panics::catch(state, || {
            workspace.read().run(settings, run, |ctx| {
                match active.recording {
                    Some(recording) => ctx.with_recorder(recording, body),
                    None => body(ctx),
                }
                .map_err(failed)
            })
        });
        caught.unwrap_or_else(|message| Err(panicked(message)))
    })
}

/// Runs `body` in `workspace` with the GIL released, so other Python
/// threads run meanwhile and Ctrl-C reaches it (see [`interrupts`]).
pub(crate) fn run<R, F>(py: Python<'_>, workspace: &Arc<Workspace>, body: F) -> PyResult<R>
where
    R: Send,
    F: for<'w> FnOnce(&Ctx<'w>) -> Result<R, Error> + Send,
{
    run_with_settings(py, workspace, settings::active(py)?, body)
}

pub(crate) fn run_unrecorded<R, F>(
    py: Python<'_>,
    workspace: &Arc<Workspace>,
    body: F,
) -> PyResult<R>
where
    R: Send,
    F: for<'w> FnOnce(&Ctx<'w>) -> Result<R, Error> + Send,
{
    run_with_settings(
        py,
        workspace,
        settings::Active {
            settings: settings::current(py)?,
            recording: None,
        },
        body,
    )
}

fn run_with_settings<R, F>(
    py: Python<'_>,
    workspace: &Arc<Workspace>,
    active: settings::Active,
    body: F,
) -> PyResult<R>
where
    R: Send,
    F: for<'w> FnOnce(&Ctx<'w>) -> Result<R, Error> + Send,
{
    STATE.with(|state| interrupts::enter(py, state))?;
    let (outcome, raised) = py.detach(move || {
        STATE.with(|state| {
            callbacks::scope(state, || {
                let sender = state.test_interrupt.take();
                let outcome = match sender {
                    Some(sender) => interrupts::send_test_interrupt(sender)
                        .map(|()| enter(state, active, workspace, body)),
                    None => Ok(enter(state, active, workspace, body)),
                };
                interrupts::leave(state);
                outcome
            })
        })
    });
    if let Some(exception) = raised.and_then(|raised| raised.into_exception(py)) {
        return Err(exception);
    }
    let result = finish(py, outcome?, workspace)?;
    interrupts::ended(py)?;
    Ok(result)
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
    let active = settings::active(py)?;
    let outcome = STATE.with(|state| enter(state, active, workspace, body));
    finish(py, outcome, workspace)
}

fn finish<R>(py: Python<'_>, outcome: Outcome<R>, workspace: &Arc<Workspace>) -> PyResult<R> {
    match outcome {
        Ok(value) => Ok(value),
        Err(failure) => Err(raise(py, *failure, workspace)),
    }
}

#[cold]
#[inline(never)]
fn raise(py: Python<'_>, failure: Failure, workspace: &Arc<Workspace>) -> PyErr {
    match failure {
        Failure::Error(error) => self::failure(py, error, workspace),
        Failure::Panic(message) => errors::internal(py, message),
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
        ErrorKind::Interrupted { interrupt, .. } if interrupt.kind == InterruptKind::Cancelled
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
