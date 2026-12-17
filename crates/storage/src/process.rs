//! The process's disk cache, configured by the environment: what the
//! bindings attach to every workspace they create.

use std::sync::{Arc, OnceLock};

use cedar_kernel::Workspace;

use crate::cache::DiskCache;

/// The process's disk cache (opened at its first use).
pub fn process_cache() -> &'static Arc<DiskCache> {
    static PROCESS: OnceLock<Arc<DiskCache>> = OnceLock::new();
    PROCESS.get_or_init(DiskCache::from_environment)
}

/// Attaches the process's disk cache to a workspace.
pub fn attach_process_cache(workspace: &Workspace) -> bool {
    process_cache().attach(workspace)
}
