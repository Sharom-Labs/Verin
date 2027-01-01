//! The step recorder: collects the steps of a computation while
//! `Settings.recording` is on.

mod trace;

pub(crate) use trace::add_subterms;
pub use trace::check_operation_step;

use std::cell::RefCell;
use std::sync::{Arc, Mutex, Weak};

use verin_format::RecordedStep;
use verin_kernel::{
    ConstructionRecord, ConstructionStep, Ctx, Expr, Facts, FunctionId, OperationRecording,
    Recorder, RuleTheorem, Settings, Step,
};

/// Collects recorded steps. Thread-safe and cheap per step: each thread
/// appends to its own buffer (no lock, no allocation for a construction
/// beyond amortized growth), and hands the buffer over when its
/// `with_recorder` scope ends, when it starts recording into another
/// recording, when it reads this one, or when it exits.
#[derive(Debug, Default)]
pub struct Recording {
    shared: Arc<Shared>,
}

#[derive(Debug, Default)]
struct Shared {
    steps: Mutex<Buffer>,
}

/// Steps kept flat: a construction's lists live in shared vectors, so
/// keeping one allocates nothing per step.
#[derive(Debug, Default)]
struct Buffer {
    entries: Vec<Entry>,
    handles: Vec<Expr>,
    theorems: Vec<RuleTheorem>,
    assumed: Vec<(Expr, Facts)>,
}

#[derive(Debug)]
enum Entry {
    /// Boxed: operation steps are rare, and inline they would triple the
    /// size of every entry.
    Operation(Box<Step>),
    Construction {
        function: FunctionId,
        output: Expr,
        /// Ends in `handles` of the arguments and then the conditions.
        arguments_end: usize,
        conditions_end: usize,
        theorems_end: usize,
        assumed_end: usize,
    },
}

impl Buffer {
    fn push_construction(&mut self, step: &ConstructionRecord<'_>) {
        self.handles.extend_from_slice(step.arguments);
        let arguments_end = self.handles.len();
        self.handles.extend_from_slice(step.conditions);
        self.theorems.extend_from_slice(step.theorems);
        self.assumed.extend_from_slice(step.assumed);
        self.entries.push(Entry::Construction {
            function: step.function,
            output: step.output,
            arguments_end,
            conditions_end: self.handles.len(),
            theorems_end: self.theorems.len(),
            assumed_end: self.assumed.len(),
        });
    }

    /// Moves `other`'s steps to the end of this buffer.
    fn append(&mut self, other: &mut Buffer) {
        let (handles, theorems, assumed) =
            (self.handles.len(), self.theorems.len(), self.assumed.len());
        self.entries
            .extend(other.entries.drain(..).map(|entry| match entry {
                Entry::Construction {
                    function,
                    output,
                    arguments_end,
                    conditions_end,
                    theorems_end,
                    assumed_end,
                } => Entry::Construction {
                    function,
                    output,
                    arguments_end: arguments_end + handles,
                    conditions_end: conditions_end + handles,
                    theorems_end: theorems_end + theorems,
                    assumed_end: assumed_end + assumed,
                },
                operation => operation,
            }));
        self.handles.append(&mut other.handles);
        self.theorems.append(&mut other.theorems);
        self.assumed.append(&mut other.assumed);
    }

    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn steps(&self) -> Vec<RecordedStep> {
        let (mut handles, mut theorems, mut assumed) = (0, 0, 0);
        self.entries
            .iter()
            .map(|entry| match entry {
                Entry::Operation(step) => RecordedStep::Operation(Step::clone(step)),
                Entry::Construction {
                    function,
                    output,
                    arguments_end,
                    conditions_end,
                    theorems_end,
                    assumed_end,
                } => {
                    let step = ConstructionStep {
                        function: *function,
                        arguments: self.handles[handles..*arguments_end].to_vec(),
                        output: *output,
                        conditions: self.handles[*arguments_end..*conditions_end].to_vec(),
                        assumed: self.assumed[assumed..*assumed_end].to_vec(),
                        theorems: self.theorems[theorems..*theorems_end].to_vec(),
                    };
                    (handles, theorems, assumed) = (*conditions_end, *theorems_end, *assumed_end);
                    RecordedStep::Construction(step)
                }
            })
            .collect()
    }
}

/// A thread's buffer, and the recording it belongs to.
struct Local {
    owner: Weak<Shared>,
    buffer: Buffer,
}

impl Local {
    /// Hands the buffered steps to their recording, if it still exists.
    fn hand_over(&mut self) {
        if self.buffer.is_empty() {
            return;
        }
        match self.owner.upgrade() {
            Some(shared) => shared.lock().append(&mut self.buffer),
            None => self.buffer = Buffer::default(),
        }
    }
}

impl Drop for Local {
    fn drop(&mut self) {
        self.hand_over();
    }
}

thread_local! {
    static LOCAL: RefCell<Local> = const {
        RefCell::new(Local {
            owner: Weak::new(),
            buffer: Buffer {
                entries: Vec::new(),
                handles: Vec::new(),
                theorems: Vec::new(),
                assumed: Vec::new(),
            },
        })
    };
}

impl Shared {
    fn lock(&self) -> std::sync::MutexGuard<'_, Buffer> {
        // A panic while appending cannot leave the lists inconsistent in
        // a way readers rely on: entries are pushed last.
        self.steps
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }
}

impl Recording {
    pub fn new() -> Recording {
        Recording::default()
    }

    /// A copy of the steps recorded so far, in order: each thread's steps
    /// in the order they finished there, threads in the order they handed
    /// their steps over.
    pub fn steps(&self) -> Vec<RecordedStep> {
        self.flush_here();
        self.shared.lock().steps()
    }

    /// The number of steps recorded so far.
    pub fn len(&self) -> usize {
        self.flush_here();
        self.shared.lock().entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Removes and returns every recorded step.
    pub fn take(&self) -> Vec<RecordedStep> {
        self.flush_here();
        let mut buffer = self.shared.lock();
        let steps = buffer.steps();
        *buffer = Buffer::default();
        steps
    }

    /// Runs `f` on this thread's buffer, first handing over any steps it
    /// holds for another recording. `None` if the buffer is in use or
    /// gone (a step recorded from a thread-local destructor).
    fn with_local<R>(&self, f: impl FnOnce(&mut Buffer) -> R) -> Option<R> {
        LOCAL
            .try_with(|local| {
                let mut local = local.try_borrow_mut().ok()?;
                if !std::ptr::eq(local.owner.as_ptr(), Arc::as_ptr(&self.shared)) {
                    local.hand_over();
                    local.owner = Arc::downgrade(&self.shared);
                }
                Some(f(&mut local.buffer))
            })
            .ok()
            .flatten()
    }

    /// Hands this thread's buffered steps for this recording over.
    fn flush_here(&self) {
        let _ = LOCAL.try_with(|local| {
            if let Ok(mut local) = local.try_borrow_mut()
                && std::ptr::eq(local.owner.as_ptr(), Arc::as_ptr(&self.shared))
            {
                local.hand_over();
            }
        });
    }
}

impl Recorder for Recording {
    fn stage_operation(&self) -> Option<OperationRecording> {
        self.flush_here();
        let staged = Arc::new(Recording::new());
        let target = self.shared.clone();
        Some(OperationRecording::new(staged.clone(), move || {
            staged.flush_here();
            target.lock().append(&mut staged.shared.lock());
        }))
    }

    fn record(&self, step: Step) {
        let mut step = Some(step);
        self.with_local(|buffer| {
            if let Some(step) = step.take() {
                buffer.entries.push(Entry::Operation(Box::new(step)));
            }
        });
        if let Some(step) = step {
            self.shared
                .lock()
                .entries
                .push(Entry::Operation(Box::new(step)));
        }
    }

    fn record_construction(&self, step: &ConstructionRecord<'_>) {
        if self
            .with_local(|buffer| buffer.push_construction(step))
            .is_none()
        {
            self.shared.lock().push_construction(step);
        }
    }

    fn flush(&self) {
        self.flush_here();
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
