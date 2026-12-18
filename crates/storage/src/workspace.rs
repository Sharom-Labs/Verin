//! One workspace's view of the disk cache: the hook `Ctx::call` consults
//! for cacheable operations, and the keys the workspace produced or used
//! (which a save file carries).

use std::sync::{Arc, Mutex};

use cedar_format::RecordedStep;
use cedar_kernel::{
    Compute, ConstructionRecord, Ctx, Error, ErrorKind, OperationId, Recorder, ResultCache, Step,
    Value,
};

use crate::cache::{DiskCache, Opened, lock};
use crate::entry::{StoredResult, read_body, verify, write_entry};
use crate::identity::BuildIdentity;

pub(crate) struct WorkspaceCache {
    disk: Arc<DiskCache>,
    /// Keys of the entries this workspace wrote or answered from, in order.
    keys: Mutex<Vec<u128>>,
}

impl WorkspaceCache {
    pub(crate) fn new(disk: Arc<DiskCache>) -> WorkspaceCache {
        WorkspaceCache {
            disk,
            keys: Mutex::new(Vec::new()),
        }
    }

    pub(crate) fn disk(&self) -> &Arc<DiskCache> {
        &self.disk
    }

    pub(crate) fn keys(&self) -> Vec<u128> {
        lock(&self.keys).clone()
    }

    fn remember(&self, key: u128) {
        let mut keys = lock(&self.keys);
        if !keys.contains(&key) {
            keys.push(key);
        }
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
                && stored.arguments == arguments;
            Ok(if same {
                Found::Answer(stored)
            } else {
                Found::Unusable
            })
        }
        // A cancellation while reading stops the call, as it would stop
        // the computation.
        Err(error) if matches!(error.kind, ErrorKind::LimitReached { .. }) => Err(error),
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
                Found::Answer(stored) if recorder.is_none() || stored.steps.is_some() => {
                    store.touch(key);
                    if let (Some(recorder), Some(steps)) = (&recorder, stored.steps) {
                        replay(recorder.as_ref(), steps);
                    }
                    self.disk.count_hit();
                    self.remember(key);
                    return stored.output;
                }
                Found::Answer(_) | Found::Unusable => {}
                Found::Damaged => store.remove(key),
            }
        }
        self.disk.count_miss();
        let start = ctx.run().clock().elapsed();
        let (output, steps) = match recorder {
            None => (compute(ctx), None),
            Some(recorder) => {
                let collector = Arc::new(Collector {
                    forward: recorder,
                    steps: Mutex::new(Vec::new()),
                });
                let output = ctx.with_recorder(collector.clone(), |ctx| compute(ctx));
                let steps = std::mem::take(&mut *lock(&collector.steps));
                (output, Some(steps))
            }
        };
        let elapsed = ctx.run().clock().elapsed().saturating_sub(start);
        if elapsed >= opened.minimum_work {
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
            output,
            steps.as_deref(),
        ) {
            Ok(bytes) => bytes,
            // Steps the format cannot hold: keep the result alone.
            Err(_) if steps.is_some() => {
                match write_entry(ctx, key, identity, operation, arguments, output, None) {
                    Ok(bytes) => bytes,
                    Err(_) => return,
                }
            }
            Err(_) => return,
        };
        if store.write(key, &bytes, &|| ctx.check().is_err()).is_ok() {
            self.disk.count_write();
            self.remember(key);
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
    steps: Mutex<Vec<RecordedStep>>,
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

    fn flush(&self) {
        self.forward.flush();
    }
}
