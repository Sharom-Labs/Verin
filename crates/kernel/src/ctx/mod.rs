mod assumed;
mod binders;
pub use binders::{ArgumentScope, BINDER_NAMES, SymbolScope};
mod construct;
pub use construct::CanonicalPolynomialCalls;
mod digest;
mod dispatch;
mod facts;
mod guards;
mod hashing;
mod instantiate;
mod leaves;
mod operators;
mod order;
mod pending;
mod piecewise;
mod polynomial_products;
pub use polynomial_products::ComplexProducts;
mod unit_products;
pub use unit_products::UnitProducts;

use std::cmp::Ordering;
use std::sync::Arc;

use verin_execution::{Interrupt, Run, StackProbe};

use crate::store::{NodeRecord, Store};
use crate::{
    BuiltinFunction, Checkpoints, ConstructionRecord, Error, Expr, FactSlotId, FunctionId,
    NodeKind, NodeView, OperationId, PropertyKey, PropertyValue, Recorder, Registry, Settings,
    Step, Workspace,
};

/// The handle every engine function receives.
///
/// Carries the workspace, the settings in effect (immutable, shared), the
/// [`Run`] (limits and cancellation), and the recording hook. Engine code
/// never reads ambient state: everything comes through here.
pub struct Ctx<'w> {
    workspace: &'w Workspace,
    settings: Arc<Settings>,
    run: &'w Run,
    stack: StackProbe,
    recorder: Option<Arc<dyn Recorder>>,
    /// The operation call in progress, from which fresh symbols derive their
    /// identity.
    invocation: Option<&'w digest::Invocation<'w>>,
    checkpoints: Option<Arc<dyn Checkpoints>>,
    /// Facts implied by conditions, while `.assume` rebuilds an expression.
    assumed: Option<Arc<assumed::AssumedScope>>,
}

impl<'w> Ctx<'w> {
    pub(crate) fn new(
        workspace: &'w Workspace,
        settings: Arc<Settings>,
        run: &'w Run,
        stack: StackProbe,
    ) -> Ctx<'w> {
        Ctx {
            workspace,
            settings,
            run,
            stack,
            recorder: None,
            invocation: None,
            checkpoints: None,
            assumed: None,
        }
    }

    #[inline]
    pub fn workspace(&self) -> &'w Workspace {
        self.workspace
    }

    #[inline]
    pub fn registry(&self) -> &'w Registry {
        self.workspace.registry()
    }

    #[inline]
    pub fn settings(&self) -> &Arc<Settings> {
        &self.settings
    }

    #[inline]
    pub fn run(&self) -> &'w Run {
        self.run
    }

    /// Stops the computation if it was cancelled or hit a limit.
    #[inline]
    pub fn check(&self) -> Result<(), Interrupt> {
        self.run.check_on_stack(self.stack)
    }

    fn nested(
        &self,
        settings: Arc<Settings>,
        recorder: Option<Arc<dyn Recorder>>,
        invocation: Option<&'w digest::Invocation<'w>>,
    ) -> Ctx<'w> {
        Ctx {
            workspace: self.workspace,
            settings,
            run: self.run,
            stack: self.stack,
            recorder,
            invocation,
            checkpoints: None,
            assumed: self.assumed.clone(),
        }
    }

    /// Runs `body` with an operation-local deadline and the same workspace,
    /// settings, assumptions and recording. The enclosing run is unchanged.
    pub fn with_time_budget<R>(
        &self,
        duration: std::time::Duration,
        body: impl FnOnce(&Ctx<'_>) -> R,
    ) -> R {
        let run = self.run.within(duration);
        let ctx = Ctx {
            workspace: self.workspace,
            settings: self.settings.clone(),
            run: &run,
            stack: self.stack,
            recorder: self.recorder.clone(),
            invocation: self.invocation,
            checkpoints: None,
            assumed: self.assumed.clone(),
        };
        body(&ctx)
    }

    /// Runs one operation with local resource caps while preserving the
    /// containing scope and its checkpoint and recording channels.
    #[doc(hidden)]
    pub fn with_call_budget<R>(
        &self,
        time: Option<std::time::Duration>,
        memory: Option<u64>,
        body: impl FnOnce(&Ctx<'_>) -> R,
    ) -> R {
        if time.is_none() && memory.is_none() {
            return body(self);
        }
        let run = self.run.within_budget(time, memory);
        let ctx = Ctx {
            workspace: self.workspace,
            settings: self.settings.clone(),
            run: &run,
            stack: self.stack,
            recorder: self.recorder.clone(),
            invocation: self.invocation,
            checkpoints: self.checkpoints.clone(),
            assumed: self.assumed.clone(),
        };
        body(&ctx)
    }

    /// Runs `body` with different settings (a nested scope).
    pub fn with_settings<R>(&self, settings: Arc<Settings>, body: impl FnOnce(&Ctx<'w>) -> R) -> R {
        body(&self.nested(settings, self.recorder.clone(), self.invocation))
    }

    /// Runs `body` with a recorder attached. Steps reach it only while the
    /// settings in effect have `recording` on.
    pub fn with_recorder<R>(
        &self,
        recorder: Arc<dyn Recorder>,
        body: impl FnOnce(&Ctx<'w>) -> R,
    ) -> R {
        // Hands the recorder this thread's buffered steps when the scope
        // ends, even by a panic.
        struct Flush<'r>(&'r dyn Recorder);
        impl Drop for Flush<'_> {
            fn drop(&mut self) {
                self.0.flush();
            }
        }
        let _flush = Flush(&*recorder);
        body(&self.nested(
            self.settings.clone(),
            Some(recorder.clone()),
            self.invocation,
        ))
    }

    /// Supplies a cache channel to the body of one dispatched operation.
    #[doc(hidden)]
    pub fn with_checkpoints<R>(
        &self,
        checkpoints: Arc<dyn Checkpoints>,
        body: impl FnOnce(&Ctx<'w>) -> R,
    ) -> R {
        let mut ctx = self.nested(
            self.settings.clone(),
            self.recorder.clone(),
            self.invocation,
        );
        ctx.checkpoints = Some(checkpoints);
        body(&ctx)
    }

    /// Loads the last persisted state for the current operation, if any.
    #[doc(hidden)]
    pub fn load_checkpoint(&self) -> Result<Option<crate::Value>, Error> {
        self.checkpoints
            .as_ref()
            .map_or(Ok(None), |channel| channel.load(self))
    }

    /// Offers state at a completed step boundary. Storage decides whether
    /// enough time has elapsed to persist it.
    #[doc(hidden)]
    pub fn checkpoint(&self, state: impl FnOnce() -> crate::Value) {
        if let Some(channel) = &self.checkpoints {
            channel.save(self, &state());
        }
    }

    #[inline]
    pub(crate) fn store(&self) -> &'w Store {
        self.workspace.store()
    }

    #[inline]
    pub(crate) fn record_of(&self, e: Expr) -> Result<&'w NodeRecord, Error> {
        self.workspace.record(e)
    }

    /// For the infallible structural queries: a handle that is not valid here
    /// is a bug in the calling engine code (bindings call `check_handle`).
    #[inline]
    fn record_or_panic(&self, e: Expr) -> &'w NodeRecord {
        match self.workspace.record(e) {
            Ok(record) => {
                if record.depth & 127 == 127 {
                    verin_execution::sample_stack();
                }
                record
            }
            Err(error) => invalid_handle(e, error),
        }
    }

    // Reading nodes.

    /// Checks that `e` belongs to this workspace and generation. Bindings call
    /// this on handles they receive; engine code only holds valid handles.
    #[inline]
    pub fn check_handle(&self, e: Expr) -> Result<(), Error> {
        self.record_of(e).map(|_| ())
    }

    /// Always inlined: every walk over expressions reads nodes through
    /// this, and whether LLVM inlines a merely `#[inline]` copy depends on
    /// how the calling crate is split into codegen units (new code in
    /// printing, never run, once made it a call there and slowed printing
    /// by 13%; found 2026-12-17 by paired A/B).
    #[inline(always)]
    pub fn view(&self, e: Expr) -> Result<NodeView<'w>, Error> {
        let record = self.record_of(e)?;
        if record.depth & 127 == 127 && verin_execution::sample_stack() {
            self.check()?;
        }
        Ok(record.node.view())
    }

    /// The kind of `e`'s node (for a guarded value, `Guarded`), without
    /// building a view.
    #[inline]
    pub fn node_kind(&self, e: Expr) -> Result<NodeKind, Error> {
        Ok(self.record_of(e)?.node.kind())
    }

    /// The unassumed operand facts and its node kind, from one record read.
    #[doc(hidden)]
    #[inline]
    pub fn stored_facts_and_kind(&self, e: Expr) -> Result<(&'w crate::Facts, NodeKind), Error> {
        let record = self.record_of(e)?;
        Ok((&record.facts, record.node.kind()))
    }

    /// Canonical structural order: depends only on structure, never on
    /// creation order or thread scheduling. `Equal` exactly when `a == b`.
    ///
    /// Panics if a handle is not valid in this workspace (see
    /// [`check_handle`](Self::check_handle)). Pending values are ordered by
    /// their specification, without forcing.
    pub fn compare(&self, a: Expr, b: Expr) -> Ordering {
        order::compare(self, a, b)
    }

    /// In a list sorted in canonical order, the positions of the nodes of
    /// one kind (for calls, of one function), found by binary search: the
    /// order sorts by kind first (integers, rationals, symbols, functions,
    /// slots, lambdas, calls, applications, guarded values, pending
    /// values) and calls by function next.
    ///
    /// Panics if a handle is not valid in this workspace (see
    /// [`check_handle`](Self::check_handle)).
    pub fn kind_range(&self, sorted: &[Expr], kind: NodeKind) -> std::ops::Range<usize> {
        let start = sorted.partition_point(|&e| order::compare_kind(self, e, kind).is_lt());
        let len = sorted[start..].partition_point(|&e| order::compare_kind(self, e, kind).is_eq());
        start..start + len
    }

    /// A stable 128-bit hash of the structure: the same on every run and
    /// machine for the same engine build. Different structures can have the
    /// same hash: compare the expressions themselves before relying on it, or
    /// use [`content_digest`](Self::content_digest).
    ///
    /// Panics if the handle is not valid in this workspace (see
    /// [`check_handle`](Self::check_handle)). A pending value hashes by its
    /// specification, without forcing; force it first where the hash must
    /// equal its result's.
    #[inline]
    pub fn content_hash(&self, e: Expr) -> u128 {
        self.record_or_panic(e).hash()
    }

    // Building calls.

    pub fn construct_builtin(
        &self,
        function: BuiltinFunction,
        arguments: &[Expr],
    ) -> Result<Expr, Error> {
        self.construct(function.id(), arguments)
    }

    #[inline]
    pub fn add(&self, a: Expr, b: Expr) -> Result<Expr, Error> {
        self.construct_builtin(BuiltinFunction::Add, &[a, b])
    }

    #[inline]
    pub fn multiply(&self, a: Expr, b: Expr) -> Result<Expr, Error> {
        self.construct_builtin(BuiltinFunction::Multiply, &[a, b])
    }

    #[inline]
    pub fn power(&self, base: Expr, exponent: Expr) -> Result<Expr, Error> {
        self.construct_builtin(BuiltinFunction::Power, &[base, exponent])
    }

    // Registry lookups.

    pub fn operation(&self, name: &str) -> Option<OperationId> {
        self.registry().operation(name)
    }

    pub fn property(&self, function: FunctionId, key: PropertyKey) -> Option<&'w PropertyValue> {
        self.registry().property(function, key)
    }

    pub fn fact_slot(&self, name: &str) -> Option<FactSlotId> {
        self.registry().fact_slot(name)
    }

    // Recording.

    pub fn recording(&self) -> bool {
        self.settings.recording && self.recorder.is_some()
    }

    /// The recorder steps go to, while recording is on. A result cache
    /// replays stored steps here, and wraps it to collect a call's steps.
    pub fn active_recorder(&self) -> Option<&Arc<dyn Recorder>> {
        self.recorder.as_ref().filter(|_| self.settings.recording)
    }

    /// Records a step if recording is on; costs nothing otherwise.
    pub fn record(&self, step: impl FnOnce() -> Step) {
        if let (true, Some(recorder)) = (self.settings.recording, &self.recorder) {
            recorder.record(step());
        }
    }

    /// Records a construction step if recording is on; costs nothing
    /// otherwise. Called by construction for rules that cite theorems.
    pub(crate) fn record_construction(&self, step: &ConstructionRecord<'_>) {
        if let (true, Some(recorder)) = (self.settings.recording, &self.recorder) {
            recorder.record_construction(step);
        }
    }
}

#[cold]
#[inline(never)]
fn invalid_handle(e: Expr, error: Error) -> ! {
    panic!("invalid handle {e:?} passed to a structural query: {error}")
}
