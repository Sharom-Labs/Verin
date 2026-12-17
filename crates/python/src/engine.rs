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

/// A `Run` for one call: limits from the settings, a fresh clock and
/// cancellation token, and the workspace's memory accounting.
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
    let outcome = py.detach(move || {
        let run = run_for(&settings, workspace);
        catch_unwind(AssertUnwindSafe(|| workspace.run(settings, &run, body)))
    });
    match outcome {
        Ok(Ok(value)) => Ok(value),
        Ok(Err(error)) => Err(errors::to_python(py, error)),
        Err(panic) => Err(errors::internal(py, panic)),
    }
}
