//! One workspace's view of the disk cache: the hook `Ctx::call` consults
//! for cacheable operations, and the keys the workspace produced or used
//! (which a save file carries).

use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::Duration;

use verin_format::RecordedStep;
use verin_kernel::{
    Checkpoints, Compute, ConstructionRecord, Ctx, Error, ErrorKind, OperationId,
    OperationRecording, Recorder, ResultCache, Step, Value,
};

use crate::cache::{DiskCache, Opened, lock};
use crate::entry::{
    Outcome, StoredResult, WriteOutcome, read_body, result_settings, verify, write_entry,
};
use crate::hash::Hasher;
use crate::identity::BuildIdentity;

pub(crate) struct WorkspaceCache {
    disk: Arc<DiskCache>,
    /// Keys of the entries this workspace wrote or answered from, in order.
    keys: OnceLock<Arc<Mutex<KeyLog>>>,
}

impl WorkspaceCache {
    pub(crate) fn new(disk: Arc<DiskCache>) -> WorkspaceCache {
        WorkspaceCache {
            disk,
            keys: OnceLock::new(),
        }
    }

    pub(crate) fn disk(&self) -> &Arc<DiskCache> {
        &self.disk
    }

    pub(crate) fn keys(&self) -> Vec<u128> {
        self.keys
            .get()
            .map_or_else(Vec::new, |keys| lock(keys).order.clone())
    }

    // A workspace that never uses the disk cache has no key log to share
    // with a checkpoint. Allocate it only when an active cache needs it.
    fn key_log(&self) -> &Arc<Mutex<KeyLog>> {
        self.keys.get_or_init(Arc::default)
    }
}

/// Keys in the order of their first use, each once.
#[derive(Default)]
struct KeyLog {
    order: Vec<u128>,
    seen: HashSet<u128>,
}

fn remember(keys: &Mutex<KeyLog>, key: u128) {
    let mut keys = lock(keys);
    if keys.seen.insert(key) {
        keys.order.push(key);
    }
}

/// What a stored file turned out to be for this call.
enum Found {
    Answer(StoredResult),
    /// Damaged or misplaced: deleted, then recomputed.
    Damaged,
    /// A sound entry for a different call (a key collision) or one that
    /// cannot be read into this workspace: recomputed, left alone.
    Unusable,
}

fn decode(
    ctx: &Ctx<'_>,
    bytes: &[u8],
    key: u128,
    identity: BuildIdentity,
    operation: OperationId,
    arguments: &[Value],
) -> Result<Found, Error> {
    let Some(entry) = verify(bytes) else {
        return Ok(Found::Damaged);
    };
    if entry.key != key || entry.identity != identity {
        return Ok(Found::Damaged);
    }
    match read_body(ctx, entry.body) {
        Ok(stored) => {
            let same = stored.operation == ctx.registry().operation_name(operation)
                && stored.settings == result_settings(ctx)
                && stored.arguments == arguments;
            Ok(if same {
                Found::Answer(stored)
            } else {
                Found::Unusable
            })
        }
        // A cancellation while reading stops the call, as it would stop
        // the computation.
        Err(error) if matches!(error.kind, ErrorKind::Interrupted { .. }) => Err(error),
        Err(error) if matches!(error.kind, ErrorKind::InvalidArgument { .. }) => Ok(Found::Damaged),
        Err(_) => Ok(Found::Unusable),
    }
}

impl ResultCache for WorkspaceCache {
    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn call(
        &self,
        ctx: &Ctx<'_>,
        operation: OperationId,
        arguments: &[Value],
        compute: Compute<'_>,
    ) -> Result<Value, Error> {
        let Some((opened, identity)) = self.disk.active(ctx.registry()) else {
            return compute(ctx);
        };
        let Ok(store) = &opened.store else {
            return compute(ctx);
        };
        let Ok(call_key) = ctx.cache_key(operation, arguments) else {
            return compute(ctx);
        };
        let key = identity.key(call_key);
        let recorder = ctx.active_recorder().cloned();
        if let Some(bytes) = store.read(key) {
            match decode(ctx, &bytes, key, identity, operation, arguments)? {
                // Inside a recording, an entry without steps is recomputed
                // with steps kept.
                Found::Answer(stored)
                    if matches!(stored.output, Outcome::Finished(_))
                        && (recorder.is_none() || stored.steps.is_some()) =>
                {
                    store.touch(key);
                    if let (Some(recorder), Some(steps)) = (&recorder, stored.steps) {
                        replay(recorder.as_ref(), steps);
                    }
                    self.disk.count_hit();
                    remember(self.key_log(), key);
                    if let Outcome::Finished(output) = stored.output {
                        return output;
                    }
                    unreachable!("finished outcome checked above");
                }
                Found::Answer(_) | Found::Unusable => {}
                Found::Damaged => store.remove(key),
            }
        }
        self.disk.count_miss();
        let start = ctx.run().clock().elapsed();
        let (output, steps, resumed) = match recorder {
            None => {
                let mut hash = Hasher::new();
                hash.bytes(b"checkpoint");
                hash.u128(key);
                let checkpoint = Arc::new(DiskCheckpoint {
                    opened: opened.clone(),
                    keys: self.key_log().clone(),
                    key: hash.finish(),
                    identity,
                    operation,
                    arguments: arguments.to_vec(),
                    last_write: Mutex::new(start),
                    resumed: AtomicBool::new(false),
                });
                let output = ctx.with_checkpoints(checkpoint.clone(), compute);
                (output, None, checkpoint.resumed.load(Ordering::Relaxed))
            }
            Some(recorder) => {
                let collector = Arc::new(Collector {
                    forward: recorder,
                    steps: Arc::default(),
                });
                let output = ctx.with_recorder(collector.clone(), |ctx| compute(ctx));
                let steps = std::mem::take(&mut *lock(&collector.steps));
                (output, Some(steps), false)
            }
        };
        let elapsed = ctx.run().clock().elapsed().saturating_sub(start);
        let best_so_far =
            matches!(&output, Ok(Value::Expr(e)) if ctx.incomplete_best_info(*e)?.is_some());
        let interrupted = matches!(
            &output,
            Err(Error {
                kind: ErrorKind::Incomplete { .. },
                ..
            })
        );
        if !best_so_far && !interrupted && (resumed || elapsed >= opened.minimum_work) {
            self.store(
                ctx, &opened, key, identity, operation, arguments, &output, steps,
            );
        }
        output
    }
}

impl WorkspaceCache {
    /// Writes an entry; results the format cannot hold are not cached, and
    /// a failed write only costs a later recomputation.
    #[allow(clippy::too_many_arguments)]
    fn store(
        &self,
        ctx: &Ctx<'_>,
        opened: &Opened,
        key: u128,
        identity: BuildIdentity,
        operation: OperationId,
        arguments: &[Value],
        output: &Result<Value, Error>,
        steps: Option<Vec<RecordedStep>>,
    ) {
        let Ok(store) = &opened.store else {
            return;
        };
        let bytes = match write_entry(
            ctx,
            key,
            identity,
            operation,
            arguments,
            WriteOutcome::Finished(output),
            steps.as_deref(),
        ) {
            Ok(bytes) => bytes,
            // Steps the format cannot hold: keep the result alone.
            Err(_) if steps.is_some() => {
                match write_entry(
                    ctx,
                    key,
                    identity,
                    operation,
                    arguments,
                    WriteOutcome::Finished(output),
                    None,
                ) {
                    Ok(bytes) => bytes,
                    Err(_) => return,
                }
            }
            Err(_) => return,
        };
        if store.write(key, &bytes, &|| ctx.check().is_err()).is_ok() {
            self.disk.count_write();
            remember(self.key_log(), key);
        }
    }
}

/// Uses the same atomic store, build identity, key checks and eviction as a
/// result, but a separate key. Recording deliberately runs from the start
/// rather than silently dropping the steps executed before a checkpoint.
struct DiskCheckpoint {
    opened: Arc<Opened>,
    keys: Arc<Mutex<KeyLog>>,
    key: u128,
    identity: BuildIdentity,
    operation: OperationId,
    arguments: Vec<Value>,
    last_write: Mutex<Duration>,
    resumed: AtomicBool,
}

impl Checkpoints for DiskCheckpoint {
    fn load(&self, ctx: &Ctx<'_>) -> Result<Option<Value>, Error> {
        let Some((store, bytes)) = self
            .opened
            .store
            .as_ref()
            .ok()
            .and_then(|store| Some((store, store.read(self.key)?)))
        else {
            return Ok(None);
        };
        match decode(
            ctx,
            &bytes,
            self.key,
            self.identity,
            self.operation,
            &self.arguments,
        )? {
            Found::Answer(StoredResult {
                output: Outcome::Checkpoint(state),
                ..
            }) => {
                store.touch(self.key);
                remember(&self.keys, self.key);
                self.resumed.store(true, Ordering::Relaxed);
                Ok(Some(state))
            }
            Found::Damaged => {
                store.remove(self.key);
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    fn save(&self, ctx: &Ctx<'_>, state: &Value) {
        let now = ctx.run().clock().elapsed();
        let mut last = lock(&self.last_write);
        if now.saturating_sub(*last) < self.opened.minimum_work {
            return;
        }
        *last = now;
        let Ok(store) = &self.opened.store else {
            return;
        };
        if let Ok(bytes) = write_entry(
            ctx,
            self.key,
            self.identity,
            self.operation,
            &self.arguments,
            WriteOutcome::Checkpoint(state),
            None,
        ) && store
            .write(self.key, &bytes, &|| ctx.check().is_err())
            .is_ok()
        {
            remember(&self.keys, self.key);
        }
    }
}

fn replay(recorder: &dyn Recorder, steps: Vec<RecordedStep>) {
    for step in steps {
        match step {
            RecordedStep::Operation(step) => recorder.record(step),
            RecordedStep::Construction(step) => recorder.record_construction(&step.as_record()),
        }
    }
}

/// Passes steps on to the recording in effect and keeps a copy, so the
/// entry stores the steps of the call that produced it.
struct Collector {
    forward: Arc<dyn Recorder>,
    steps: Arc<Mutex<Vec<RecordedStep>>>,
}

impl Recorder for Collector {
    fn record(&self, step: Step) {
        lock(&self.steps).push(RecordedStep::Operation(step.clone()));
        self.forward.record(step);
    }

    fn record_construction(&self, step: &ConstructionRecord<'_>) {
        lock(&self.steps).push(RecordedStep::Construction(step.to_step()));
        self.forward.record_construction(step);
    }

    /// Stages both copies where the recording stages its own, so that the
    /// steps of a failed inner call reach neither.
    fn stage_operation(&self) -> Option<OperationRecording> {
        let forward = self.forward.stage_operation()?;
        let staged = Arc::new(Collector {
            forward: forward.recorder.clone(),
            steps: Arc::default(),
        });
        let (kept, steps) = (self.steps.clone(), staged.steps.clone());
        Some(OperationRecording::new(staged, move || {
            lock(&kept).append(&mut lock(&steps));
            forward.commit();
        }))
    }

    fn flush(&self) {
        self.forward.flush();
    }
}
