//! The disk cache and save files.
//!
//! - **The disk cache** ([`DiskCache`]) stores results of operations
//!   declared cacheable, keyed by the call's content hash, the settings
//!   that can change its result, and the engine build
//!   ([`BuildIdentity`]). Attached to a workspace, it is consulted by
//!   `Ctx::call`; a damaged entry or an unusable disk is a miss, never an
//!   answer. Layout and robustness: [`disk`](crate::disk) (`src/disk/mod.rs`).
//! - **Save files** ([`save`], [`load`]) hold values by name, the published symbol
//!   registry, and optionally the workspace's cache entries.
//!
//! Formats: `CACH` (one cache entry, `src/entry.rs`) and `WORK` (a save
//! file, `src/save/format.rs`), both on the shared header and value
//! encoding of `verin_format`.

mod cache;
mod clock;
mod config;
mod disk;
mod entry;
mod hash;
mod identity;
mod process;
mod save;
mod status;
mod workspace;

use verin_kernel::{Error, ErrorKind};

pub use cache::DiskCache;
pub use clock::WallClock;
pub use config::{
    CACHE_VARIABLE, CacheConfig, DEFAULT_MINIMUM_WORK, DEFAULT_SIZE_LIMIT, DIRECTORY_VARIABLE,
    Refusal, platform_folder,
};
pub use disk::SweepReport;
pub use entry::{ENTRY_TAG, ENTRY_VERSION};
#[doc(hidden)]
pub use hash::checksum;
pub use identity::{BuildIdentity, ENGINE_VERSION, SOURCE_STAMP};
pub use process::{attach_process_cache, process_cache};
pub use save::{
    DEFAULT_SAVE_CACHE_LIMIT, SaveOptions, Saved, SavedItem, SavedWork, WORK_TAG, WORK_VERSION,
    decode_expression, encode_expression, load, save,
};
pub use status::{CacheStatistics, CacheStatus};

pub(crate) fn invalid(message: impl Into<String>) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "bytes".into(),
        },
        message,
    )
}
