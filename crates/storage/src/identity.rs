//! The engine build identity: part of every cache key, so one build never
//! reads another build's results.
//!
//! It is a digest (128 bits of SHA-256) of
//!
//! 1. the cache entry format version;
//! 2. the engine version (`CARGO_PKG_VERSION`);
//! 3. the source stamp: `VERIN_SOURCE_STAMP` as it was when this crate was
//!    compiled, or an explicit stamp baked into the host such as Python's
//!    `VERIN_PYTHON_SOURCE_STAMP`. The stamp produced by `just/source_stamp.py`
//!    hashes the engine sources so identical sources give identical identities
//!    on every machine, and an edit gives a new one;
//! 4. the registry's fingerprint: every declared operation, function,
//!    certificate kind, fact slot, and property (so a host that links fewer
//!    areas never shares results with one that links more);
//! 5. the Lean rule theorems the checkers accept.
//!
//! Nothing compares what two identities were made from, so the digest must be
//! one that no two builds share; the key of a call, in contrast, only says
//! which file to open.
//!
//! A build without a source stamp has no identity: an edited development
//! build could otherwise serve answers computed by the code before the
//! edit. Its cache is unavailable, and `cache_status()` says why.

use verin_execution::Sha256;
use verin_kernel::Registry;

use crate::entry::ENTRY_VERSION;
use crate::hash::Hasher;

/// Identifies one engine build: equal for identical sources and linked
/// areas, different after any change to either.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BuildIdentity(pub u128);

/// The source stamp compiled into this build, if any.
pub const SOURCE_STAMP: Option<&str> = option_env!("VERIN_SOURCE_STAMP");

/// The engine version.
pub const ENGINE_VERSION: &str = env!("CARGO_PKG_VERSION");

impl BuildIdentity {
    /// The identity of a build with this source stamp and registry.
    pub fn new(source_stamp: &str, registry: &Registry) -> BuildIdentity {
        let mut digest = Sha256::new();
        let mut part = |bytes: &[u8]| {
            digest.update(&(bytes.len() as u64).to_le_bytes());
            digest.update(bytes);
        };
        part(&ENTRY_VERSION.to_le_bytes());
        part(ENGINE_VERSION.as_bytes());
        part(source_stamp.as_bytes());
        part(&registry.fingerprint().to_le_bytes());
        for theorem in verin_format::theorems::KNOWN_THEOREMS {
            part(theorem.as_bytes());
        }
        BuildIdentity(digest.finish_u128())
    }

    /// The identity of this build, or why it has none.
    pub fn current(registry: &Registry) -> Result<BuildIdentity, String> {
        match SOURCE_STAMP {
            Some(stamp) if !stamp.is_empty() => Ok(BuildIdentity::new(stamp, registry)),
            _ => Err(
                "this build has no source stamp (VERIN_SOURCE_STAMP was not set when it was \
                 compiled), so its results could be confused with those of an edited build"
                    .to_string(),
            ),
        }
    }

    /// The cache key of a call: the kernel's key (operation, arguments,
    /// result settings) combined with this identity. It names the file; a
    /// hit is decided by what the file says it is the answer to.
    pub fn key(&self, call_key: u128) -> u128 {
        let mut hasher = Hasher::new();
        hasher.u128(self.0);
        hasher.u128(call_key);
        hasher.finish()
    }
}
