//! The engine boundary: the process-default workspace, settings per thread,
//! and one `Run` per call.

use std::cell::RefCell;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Arc, OnceLock};

use cedar::{CancelToken, Clock, Ctx, Error, Limits, Run, Settings, Workspace};
use pyo3::prelude::*;

use crate::errors;

/// One workspace per process; `with Workspace():` will push isolated ones.
pub(crate) fn workspace() -> &'static Workspace {
    static DEFAULT: OnceLock<Workspace> = OnceLock::new();
    DEFAULT.get_or_init(|| Workspace::new(cedar::registry()))
}

thread_local! {
    /// The settings in effect on this thread. There is no global layer:
    /// `with settings(...)` scopes will push and pop here.
    static SETTINGS: RefCell<Arc<Settings>> = RefCell::new(Arc::new(Settings::default()));
}

pub(crate) fn settings() -> Arc<Settings> {
    SETTINGS.with(|settings| settings.borrow().clone())
}

/// A `Run` for one call: limits from the settings, a clock started now,
/// a cancellation token, and the workspace's memory accounting.
fn run_for(settings: &Settings, workspace: &Workspace) -> Run {
    Run::new(
        Limits {
            time_limit: settings.time_limit,
            memory_limit: settings.memory_limit,
            memory_limit_engine: settings.memory_limit_engine,
        },
        Clock::system(),
        CancelToken::new(),
        workspace.engine_memory().clone(),
        settings.threads,
    )
}

thread_local! {
    /// The last `Run` built on this thread and the settings it was built
    /// from, reused while the settings are the same and have no time limit
    /// (with one, the clock must start at each call). Saves building a run
    /// (three shared counters) on every call.
    static RUN: RefCell<Option<(Arc<Settings>, Run)>> = const { RefCell::new(None) };
}

/// Calls `body` with a run for `settings`, reusing this thread's when it
/// can. A nested call that finds the cached run in use builds its own.
fn with_run<R>(
    settings: Arc<Settings>,
    workspace: &Workspace,
    body: impl FnOnce(Arc<Settings>, &Run) -> R,
) -> R {
    if settings.time_limit.is_some() {
        let run = run_for(&settings, workspace);
        return body(settings, &run);
    }
    RUN.with(|cell| {
        let reusable = matches!(
            &*cell.borrow(),
            Some((built_from, _)) if Arc::ptr_eq(built_from, &settings)
        );
        if !reusable && let Ok(mut cached) = cell.try_borrow_mut() {
            *cached = Some((settings.clone(), run_for(&settings, workspace)));
        }
        match &*cell.borrow() {
            Some((built_from, run)) if Arc::ptr_eq(built_from, &settings) => body(settings, run),
            _ => {
                let run = run_for(&settings, workspace);
                body(settings, &run)
            }
        }
    })
}

/// Runs `body` in the current workspace with the GIL released. Engine
/// errors become Cedar exceptions; a panic (a bug in Cedar) becomes
/// `InternalError` instead of crashing the interpreter.
///
/// Ctrl-C does not interrupt yet: `Run::check` cannot call into Python
/// while the GIL is released, so it needs a cancellation token that a
/// SIGINT handler flips (see the hand-in notes).
pub(crate) fn run<R, F>(py: Python<'_>, body: F) -> PyResult<R>
where
    R: Send,
    F: for<'w> FnOnce(&Ctx<'w>) -> Result<R, Error> + Send,
{
    let settings = settings();
    let workspace = workspace();
    let outcome = py.detach(move || enter(settings, workspace, body));
    finish(py, outcome)
}

/// Like [`run`], but keeps the GIL: for the fixed operator fast paths,
/// where releasing and retaking the GIL (about 600 instructions) would cost
/// more than the construction itself. Other Python threads wait while the
/// call runs, as they do for any operation in pure-Python libraries.
pub(crate) fn run_attached<R, F>(py: Python<'_>, body: F) -> PyResult<R>
where
    F: for<'w> FnOnce(&Ctx<'w>) -> Result<R, Error>,
{
    let outcome = enter(settings(), workspace(), body);
    finish(py, outcome)
}

type Outcome<R> = std::thread::Result<Result<R, Error>>;

fn enter<R, F>(settings: Arc<Settings>, workspace: &Workspace, body: F) -> Outcome<R>
where
    F: for<'w> FnOnce(&Ctx<'w>) -> Result<R, Error>,
{
    with_run(settings, workspace, |settings, run| {
        catch_unwind(AssertUnwindSafe(|| workspace.run(settings, run, body)))
    })
}

fn finish<R>(py: Python<'_>, outcome: Outcome<R>) -> PyResult<R> {
    match outcome {
        Ok(Ok(value)) => Ok(value),
        Ok(Err(error)) => Err(errors::to_python(py, error)),
        Err(panic) => Err(errors::internal(py, panic)),
    }
}
