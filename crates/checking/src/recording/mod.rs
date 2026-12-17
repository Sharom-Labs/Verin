//! The step recorder: collects the steps of a computation while
//! `Settings.recording` is on.

mod trace;

use std::sync::{Arc, Mutex};

use cedar_kernel::{ConstructionStep, Ctx, Recorder, Settings, Step};

/// One recorded step, in the order it finished: inner steps (the
/// constructions an operation performed) come before the operation's own.
#[derive(Clone, Debug, PartialEq)]
pub enum RecordedStep {
    /// A dispatched operation call.
    Operation(Step),
    /// A construction whose rule cited theorems.
    Construction(ConstructionStep),
}

/// Collects recorded steps. Thread-safe: steps from several threads append
/// to one list under a lock taken once per step, and only while recording.
#[derive(Debug, Default)]
pub struct Recording {
    steps: Mutex<Vec<RecordedStep>>,
}

impl Recording {
    pub fn new() -> Recording {
        Recording::default()
    }

    /// A copy of the steps recorded so far, in order.
    pub fn steps(&self) -> Vec<RecordedStep> {
        self.lock().clone()
    }

    /// The number of steps recorded so far.
    pub fn len(&self) -> usize {
        self.lock().len()
    }

    pub fn is_empty(&self) -> bool {
        self.lock().is_empty()
    }

    /// Removes and returns every recorded step.
    pub fn take(&self) -> Vec<RecordedStep> {
        std::mem::take(&mut *self.lock())
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, Vec<RecordedStep>> {
        // A panic while pushing cannot leave the list half-written.
        self.steps
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }
}

impl Recorder for Recording {
    fn record(&self, step: Step) {
        self.lock().push(RecordedStep::Operation(step));
    }

    fn record_construction(&self, step: ConstructionStep) {
        self.lock().push(RecordedStep::Construction(step));
    }
}

/// Runs `body` with recording on (the settings in effect, with `recording`
/// set) and a fresh [`Recording`] attached; returns both.
pub fn record<'w, R>(ctx: &Ctx<'w>, body: impl FnOnce(&Ctx<'w>) -> R) -> (R, Arc<Recording>) {
    let recording = Arc::new(Recording::new());
    let settings = Arc::new(Settings {
        recording: true,
        ..Settings::clone(ctx.settings())
    });
    let result = ctx.with_recorder(recording.clone(), |ctx| ctx.with_settings(settings, body));
    (result, recording)
}
