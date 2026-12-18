//! `verin_workspace` and `verin_context`: the two objects a C program opens
//! and closes.
//!
//! A workspace holds every expression (handles are plain 64-bit values,
//! never freed one by one). A context is one thread's way into a workspace:
//! it holds the scoped settings for its calls, the cancellation
//! flag another thread may set, and the last error. Each engine call enters
//! [`call`], which builds the [`Run`], catches panics, and records errors.

use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};
use std::sync::{Arc, Mutex, TryLockError};
use std::time::Duration;

use verin::{CancelToken, Clock, Ctx, Error, ErrorKind, Limits, Run, Settings, Workspace};

use crate::errors::ErrorRecord;
use crate::panics;
use crate::status::{self, Status};
use verin_session::{Generation, Session, Shared, settings::Changes};

/// `verin_workspace`: shared by every context opened on it, so it lives
/// until the program has freed it and every one of its contexts.
pub struct WorkspaceHandle {
    pub workspace: Shared,
}

impl WorkspaceHandle {
    /// A new workspace with the process's disk cache attached, as in
    /// Python.
    pub fn new() -> WorkspaceHandle {
        let workspace = Arc::new(Workspace::new(verin::registry()));
        verin_storage::attach_process_cache(&workspace);
        WorkspaceHandle {
            workspace: Generation::shared(workspace),
        }
    }
}

impl Default for WorkspaceHandle {
    fn default() -> Self {
        WorkspaceHandle::new()
    }
}

const IDLE: u8 = 0;
const RUNNING: u8 = 1;
const INTERRUPTED: u8 = 2;

/// `verin_context`.
pub struct Context {
    workspace: Shared,
    /// Idle, running a call, or running one that was cancelled.
    call: AtomicU8,
    /// Read by the run's cancellation token; set only while a call runs.
    cancelled: Arc<AtomicBool>,
    /// Held for the length of a call, so a second thread using the same
    /// context at once is told so instead of racing.
    state: Mutex<State>,
}

struct State {
    session: Session,
    settings: Arc<Settings>,
    /// Reused between calls when there is no time limit (with one, the
    /// clock must start at each call).
    run: Option<Run>,
    error: Option<Box<ErrorRecord>>,
}

impl Context {
    pub fn new(workspace: Arc<Workspace>) -> Context {
        Self::shared(Generation::shared(workspace))
    }
    pub(crate) fn shared(workspace: Shared) -> Context {
        Context {
            workspace,
            call: AtomicU8::new(IDLE),
            cancelled: Arc::new(AtomicBool::new(false)),
            state: Mutex::new(State {
                session: Session::default(),
                settings: Arc::new(Settings::default()),
                run: None,
                error: None,
            }),
        }
    }

    pub fn workspace(&self) -> &Shared {
        &self.workspace
    }

    fn run_for(&self, workspace: &Workspace, settings: &Settings) -> Run {
        Run::new(
            Limits {
                time_limit: settings.time_limit,
                memory_limit: settings.memory_limit,
                memory_limit_engine: settings.memory_limit_engine,
            },
            Clock::system(),
            CancelToken::from_flag(self.cancelled.clone()),
            workspace.engine_memory().clone(),
            settings.threads,
        )
    }

    /// Cancels the call running on this context, if any. Safe from any
    /// thread and from a signal handler (atomic operations only).
    pub fn cancel(&self) -> bool {
        let cancelled = self
            .call
            .compare_exchange(RUNNING, INTERRUPTED, Ordering::SeqCst, Ordering::SeqCst)
            .is_ok();
        if cancelled {
            self.cancelled.store(true, Ordering::SeqCst);
        }
        cancelled
    }

    /// Changes the settings for later calls (not while a call runs).
    pub(crate) fn change(&self, change: impl FnOnce() -> Result<Changes, Error>) -> Status {
        let Some(mut state) = self.lock() else {
            return status::USAGE_ERROR;
        };
        state.error = None;
        let outcome = panics::catch(|| {
            let changes = change()?;
            state.settings = Arc::new(changes.apply(&state.settings));
            state.run = None;
            Ok(())
        });
        finish(&mut state, outcome)
    }

    /// The last call's error; null after a call that succeeded.
    pub fn error(&self) -> *const ErrorRecord {
        match self.lock() {
            Some(state) => state
                .error
                .as_deref()
                .map_or(std::ptr::null(), std::ptr::from_ref),
            None => std::ptr::null(),
        }
    }

    fn lock(&self) -> Option<std::sync::MutexGuard<'_, State>> {
        match self.state.try_lock() {
            Ok(guard) => Some(guard),
            // A panic is always caught inside the lock, so poisoning means
            // nothing; recover the state.
            Err(TryLockError::Poisoned(poisoned)) => Some(poisoned.into_inner()),
            Err(TryLockError::WouldBlock) => None,
        }
    }
}

/// Runs one engine call on `context`: settings and run, panics caught,
/// the error (if any) recorded for `verin_context_error`. Returns its
/// status. A null context, or one another thread is using right now, is a
/// usage error with no error object (there is nowhere to put one).
pub fn call(context: Option<&Context>, body: impl FnOnce(&Ctx<'_>) -> Result<(), Error>) -> Status {
    session_call(context, |ctx, _, _| body(ctx))
}

pub(crate) fn binding_call(
    context: Option<&Context>,
    body: impl FnOnce(&verin::Resumable<'_, '_>) -> Result<(), Error>,
) -> Status {
    session_call(context, |ctx, s, _| s.binding(ctx, body))
}

pub(crate) fn session_call(
    context: Option<&Context>,
    body: impl FnOnce(&Ctx<'_>, &mut Session, &Arc<Workspace>) -> Result<(), Error>,
) -> Status {
    let Some(context) = context else {
        return status::USAGE_ERROR;
    };
    let Some(mut state) = context.lock() else {
        return status::USAGE_ERROR;
    };
    state.error = None;
    let Ok(generation) = context.workspace.try_read() else {
        return finish(
            &mut state,
            Ok(Err(crate::raw::invalid(
                "workspace",
                "workspace restarting; retry the call",
            ))),
        );
    };
    let state = &mut *state;
    let settings = state.settings.clone();
    let built;
    let run = match (&state.run, settings.time_limit) {
        (Some(run), None) => run,
        (None, None) => state
            .run
            .insert(context.run_for(&generation.workspace, &settings)),
        (_, Some(_)) => {
            built = context.run_for(&generation.workspace, &settings);
            &built
        }
    };
    context.call.store(RUNNING, Ordering::SeqCst);
    let mut pending = None;
    let outcome = panics::catch(|| {
        state.session.enter(generation.epoch);
        generation.workspace.run(settings, run, |ctx| {
            let result = state
                .session
                .run(ctx, |ctx, s| body(ctx, s, &generation.workspace));
            if matches!(
                &result,
                Err(Error {
                    kind: ErrorKind::LimitReached { .. },
                    ..
                })
            ) {
                pending = state.session.pending(ctx, |name| {
                    crate::operations::by_name(name).is_some_and(|info| {
                        matches!(info.result.to_bytes(), b"expression" | b"condition")
                    })
                });
            }
            result
        })
    });
    if context.call.swap(IDLE, Ordering::SeqCst) == INTERRUPTED {
        // `cancel` stores the flag right after its state change: wait for
        // it, then clear it so the next call starts uncancelled.
        while !context.cancelled.load(Ordering::SeqCst) {
            std::hint::spin_loop();
        }
        context.cancelled.store(false, Ordering::SeqCst);
    }
    let status = finish(state, outcome);
    if let (Some(error), Some(pending)) = (&mut state.error, pending) {
        error.resume = Some(pending);
    }
    status
}
fn finish(state: &mut State, outcome: Result<Result<(), Error>, String>) -> Status {
    let error = match outcome {
        Ok(Ok(())) => return status::OK,
        Ok(Err(error)) => error,
        Err(message) => Error::new(
            ErrorKind::Internal,
            format!("a bug in Verin: {message}; please report it"),
        ),
    };
    let record = Box::new(ErrorRecord::new(error));
    let status = record.category();
    state.error = Some(record);
    status
}

/// A limit in seconds from C: 0 means none; negative or not a number is an
/// error.
pub fn time_limit(seconds: f64) -> Result<Option<Duration>, ()> {
    if seconds == 0.0 {
        return Ok(None);
    }
    Duration::try_from_secs_f64(seconds)
        .ok()
        .filter(|d| !d.is_zero())
        .map(Some)
        .ok_or(())
}
