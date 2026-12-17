use std::sync::Arc;

use cedar_execution::{EngineMemory, Run};

use crate::{Ctx, Registry, Settings, WorkspaceId};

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
}

impl Workspace {
    pub fn new(registry: Arc<Registry>) -> Workspace {
        todo!("{:p}", Arc::as_ptr(&registry))
    }

    pub fn id(&self) -> WorkspaceId {
        self.id
    }

    pub fn registry(&self) -> &Registry {
        &self.registry
    }

    /// Bytes this workspace has accounted for. Returns to zero when it is
    /// dropped or restarted (tests check this to find leaks).
    pub fn engine_memory(&self) -> &EngineMemory {
        &self.memory
    }

    /// Runs `body` with a context for this workspace. This is the call scope
    /// every binding enters: `workspace.run(settings, run, |ctx| ...)`.
    pub fn run<R>(&self, settings: Arc<Settings>, run: &Run, body: impl FnOnce(&Ctx<'_>) -> R) -> R {
        let ctx = Ctx::new(self, settings, run);
        body(&ctx)
    }

    /// Starts a new generation: symbols, nodes, pending values, and
    /// fresh-symbol state are discarded. Handles from older generations
    /// are rejected from now on.
    pub fn restart(&mut self) {
        todo!()
    }
}
