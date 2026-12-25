pub(crate) mod guard_memo;
mod ids;

use std::sync::{Arc, OnceLock};

use verin_execution::{EngineMemory, Run};

use crate::store::{NodeRecord, Store};
use crate::{Ctx, Error, ErrorKind, Expr, Registry, ResultCache, Settings, WorkspaceId};

/// Everything a session builds: interned nodes, symbol definitions, pending
/// values, and the current generation.
///
/// Shared safely between threads: interning is concurrent and one-result
/// (two threads building the same node get the same handle). Python has one
/// default workspace per process; `with Workspace():` isolates.
pub struct Workspace {
    id: WorkspaceId,
    registry: Arc<Registry>,
    memory: EngineMemory,
    generation: u16,
    store: Store,
    result_cache: OnceLock<Arc<dyn ResultCache>>,
    pub(crate) guard_memo: OnceLock<guard_memo::GuardMemo>,
}

impl Workspace {
    pub fn new(registry: Arc<Registry>) -> Workspace {
        Workspace::with_engine_memory(registry, EngineMemory::new())
    }

    /// A workspace that accounts its memory to `memory`. Pass the same
    /// counter to the [`Run`]s that use the workspace, so
    /// `memory_limit_engine` sees the workspace's allocations.
    pub fn with_engine_memory(registry: Arc<Registry>, memory: EngineMemory) -> Workspace {
        let (id, generation) = ids::acquire();
        Workspace {
            id: WorkspaceId(id),
            registry,
            store: Store::new(memory.clone()),
            memory,
            generation,
            result_cache: OnceLock::new(),
            guard_memo: OnceLock::new(),
        }
    }

    pub fn id(&self) -> WorkspaceId {
        self.id
    }

    pub fn registry(&self) -> &Registry {
        &self.registry
    }

    /// Bytes this workspace has accounted for. Returns to its starting value
    /// when the workspace is dropped or restarted (tests check this to find
    /// leaks).
    pub fn engine_memory(&self) -> &EngineMemory {
        &self.memory
    }

    /// The stable content hash of `e` (as [`Ctx::content_hash`]), without
    /// entering a call scope: for bindings' hash functions. Raises for a
    /// handle from another workspace or generation.
    pub fn content_hash(&self, e: Expr) -> Result<u128, Error> {
        Ok(self.record(e)?.hash())
    }

    /// Whether an expression contains pending nodes, without entering a call.
    pub fn has_pending(&self, e: Expr) -> Result<bool, Error> {
        Ok(self
            .record(e)?
            .facts
            .bits
            .contains(crate::FactBits::HAS_PENDING))
    }

    /// The value and display-only names of an outer binder annotation.
    /// This reads one node, so equality need not enter an engine stack.
    #[doc(hidden)]
    pub fn binder_names(&self, e: Expr) -> Result<Option<(Expr, &[Expr])>, Error> {
        Ok(match self.record(e)?.node.view() {
            crate::NodeView::Call {
                function,
                arguments: [value, names @ ..],
            } if self.registry().function(crate::BINDER_NAMES) == Some(function) => {
                Some((*value, names))
            }
            _ => None,
        })
    }

    /// Attaches the result cache that calls to cacheable operations consult
    /// (implemented by `verin-storage`). Once per workspace: returns the
    /// cache back if one is already attached. Without one, nothing is
    /// cached.
    pub fn attach_result_cache(
        &self,
        cache: Arc<dyn ResultCache>,
    ) -> Result<(), Arc<dyn ResultCache>> {
        self.result_cache.set(cache)
    }

    /// The attached result cache, if any.
    #[inline]
    pub fn result_cache(&self) -> Option<&Arc<dyn ResultCache>> {
        self.result_cache.get()
    }

    /// Runs `body` with a context for this workspace. This is the call scope
    /// every binding enters: `workspace.run(settings, run, |ctx| ...)`.
    #[inline]
    pub fn run<R>(
        &self,
        settings: Arc<Settings>,
        run: &Run,
        body: impl FnOnce(&Ctx<'_>) -> R,
    ) -> R {
        verin_execution::on_engine_stack_with_probe(|probe| {
            let ctx = Ctx::new(self, settings, run, probe);
            body(&ctx)
        })
    }

    /// Starts a new generation: symbols, nodes, pending values, and
    /// fresh-symbol state are discarded. Handles from older generations
    /// are rejected from now on.
    pub fn restart(&mut self) {
        if let Some(generation) = self.generation.checked_add(1) {
            self.generation = generation;
        } else {
            // The old identifier is retired; it can never be assigned again.
            let (id, generation) = ids::acquire();
            self.id = WorkspaceId(id);
            self.generation = generation;
        }
        self.store = Store::new(self.memory.clone());
        self.guard_memo.take();
    }

    pub(crate) fn store(&self) -> &Store {
        &self.store
    }

    #[inline]
    pub(crate) fn handle(&self, index: u32) -> Expr {
        Expr::new(self.id, self.generation, index)
    }

    /// The record behind a handle, after checking that the handle belongs to
    /// this workspace and generation.
    #[inline]
    pub(crate) fn record(&self, e: Expr) -> Result<&NodeRecord, Error> {
        if e.workspace() != self.id {
            return Err(mismatch());
        }
        if e.generation() != self.generation {
            return Err(stale());
        }
        match self.store.node(e.index()) {
            Some(record) => Ok(record),
            None => Err(stale()),
        }
    }
}

#[cold]
fn mismatch() -> Error {
    Error::new(
        ErrorKind::WorkspaceMismatch,
        "this value belongs to another workspace; values from different workspaces cannot be combined",
    )
}

#[cold]
fn stale() -> Error {
    Error::new(
        ErrorKind::StaleHandle,
        "this value is from before the workspace was restarted; rebuild it in the current workspace",
    )
}

impl Drop for Workspace {
    fn drop(&mut self) {
        if let Some(generation) = self.generation.checked_add(1) {
            ids::release(self.id.0, generation);
        }
        // Never release an identifier whose next generation would wrap.
    }
}
