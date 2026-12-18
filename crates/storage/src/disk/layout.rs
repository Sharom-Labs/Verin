//! File names in the entries directory.
//!
//! ```text
//! <cache folder>/entries-v3/      one directory per entry format version
//!     3f/                         256 shards: the key's first byte, in hex
//!         3fa2…c1.entry           one entry: the key, 32 hex digits
//!         3fa2…c1.<process>-<n>.tmp   being written; renamed into place
//! ```

use std::path::{Path, PathBuf};

use crate::entry::ENTRY_VERSION;

pub(crate) const ENTRY_EXTENSION: &str = "entry";
pub(crate) const TEMPORARY_EXTENSION: &str = "tmp";

/// The directory for this entry format version, under the cache folder.
pub(crate) fn entries_directory(folder: &Path) -> PathBuf {
    folder.join(format!("entries-v{ENTRY_VERSION}"))
}

pub(crate) fn hex(key: u128) -> String {
    format!("{key:032x}")
}

pub(crate) fn shard(root: &Path, key: u128) -> PathBuf {
    root.join(format!("{:02x}", (key >> 120) as u8))
}

pub(crate) fn entry_path(root: &Path, key: u128) -> PathBuf {
    shard(root, key).join(format!("{}.{ENTRY_EXTENSION}", hex(key)))
}

pub(crate) fn temporary_path(root: &Path, key: u128, counter: u64) -> PathBuf {
    shard(root, key).join(format!(
        "{}.{}-{counter}.{TEMPORARY_EXTENSION}",
        hex(key),
        std::process::id()
    ))
}

/// Whether a directory name is a shard (two lowercase hex digits).
pub(crate) fn is_shard_name(name: &str) -> bool {
    name.len() == 2
        && name
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// The key an entry file's stem names (32 lowercase hex digits).
pub(crate) fn parse_entry_name(stem: &str) -> Option<u128> {
    if stem.len() != 32
        || !stem
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    {
        return None;
    }
    u128::from_str_radix(stem, 16).ok()
}
