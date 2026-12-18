//! Saving values by name, and loading them back as a read-only mapping.
//!
//! A save file holds the values, the complete published symbol registry (re-created by
//! name, decorations, and domain in the loading workspace, so a different
//! definition there raises `NameConflict`), and optionally the cache
//! entries the workspace produced or used. Other engine builds ignore those
//! entries; the values still load. The format is data only: loading never
//! runs code.

mod format;
mod item;

use std::collections::HashSet;

use verin_kernel::{Ctx, Error, ErrorKind, Expr, Value};

pub use format::{WORK_TAG, WORK_VERSION};
pub use item::SavedItem;

use crate::clock::WallClock;
use crate::identity::ENGINE_VERSION;
use crate::workspace::WorkspaceCache;

/// The default cap on cache entries carried by a save file: 100 MB.
pub const DEFAULT_SAVE_CACHE_LIMIT: u64 = 100_000_000;

#[derive(Clone, Debug)]
pub struct SaveOptions {
    /// Carry the cache entries this workspace produced or used.
    pub include_cache: bool,
    /// Entries beyond this many bytes in total are left out (oldest kept).
    pub cache_size_limit: u64,
    /// The source of the save date.
    pub clock: WallClock,
}

impl Default for SaveOptions {
    fn default() -> SaveOptions {
        SaveOptions {
            include_cache: true,
            cache_size_limit: DEFAULT_SAVE_CACHE_LIMIT,
            clock: WallClock::System,
        }
    }
}

/// A finished save: the file's bytes and what went into it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Saved {
    pub bytes: Vec<u8>,
    pub cache_entries: usize,
    /// Entries left out by the size cap.
    pub cache_entries_left_out: usize,
}

/// A loaded save file: a read-only mapping from names to items.
#[derive(Clone, Debug, PartialEq)]
pub struct SavedWork {
    items: Vec<(String, SavedItem)>,
    pub engine_version: String,
    /// Whole seconds since the Unix epoch.
    pub saved_at: u64,
    pub cache_entries: usize,
    /// Entries stored in this process's cache (same engine build only).
    pub cache_entries_imported: usize,
}

impl SavedWork {
    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.items.iter().map(|(name, _)| name.as_str())
    }

    pub fn get(&self, name: &str) -> Option<&SavedItem> {
        self.items
            .iter()
            .find(|(item_name, _)| item_name == name)
            .map(|(_, item)| item)
    }

    pub fn items(&self) -> &[(String, SavedItem)] {
        &self.items
    }
}

/// Encodes `items` (names must be distinct) in the context's workspace.
/// Pending values are computed first.
pub fn save(
    ctx: &Ctx<'_>,
    items: &[(String, SavedItem)],
    options: &SaveOptions,
) -> Result<Saved, Error> {
    let mut seen = HashSet::new();
    if let Some((name, _)) = items.iter().find(|(name, _)| !seen.insert(name.as_str())) {
        return Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "names".into(),
            },
            format!("the name '{name}' is given twice; each saved value needs its own name"),
        ));
    }
    let items = items
        .iter()
        .map(|(name, item)| Ok((name.clone(), item.forced(ctx)?)))
        .collect::<Result<Vec<_>, Error>>()?;
    let mut entries = Vec::new();
    if options.include_cache
        && let Some(cache) = workspace_cache(ctx)
    {
        entries = cache.disk().export(ctx.registry(), &cache.keys());
    }
    let mut total = 0u64;
    let kept = entries
        .iter()
        .take_while(|entry| {
            total += entry.len() as u64;
            total <= options.cache_size_limit
        })
        .count();
    let contents = format::Contents {
        engine_version: ENGINE_VERSION.to_string(),
        saved_at: options.clock.seconds(),
        symbols: ctx.workspace_symbols(),
        items,
        cache_entries: entries[..kept].iter().map(Vec::as_slice).collect(),
    };
    Ok(Saved {
        bytes: format::write(ctx, &contents)?,
        cache_entries: kept,
        cache_entries_left_out: entries.len() - kept,
    })
}

/// Encodes one expression for a host serializer, with no cache or unrelated
/// workspace data. It is the same data-only WORK format used by save files.
#[doc(hidden)]
pub fn encode_expression(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<u8>, Error> {
    let value = SavedItem::Value(Value::Expr(ctx.force_tree(e)?));
    format::write(
        ctx,
        &format::Contents {
            engine_version: ENGINE_VERSION.to_owned(),
            saved_at: 0,
            symbols: Vec::new(),
            items: vec![("value".into(), value)],
            cache_entries: Vec::new(),
        },
    )
}

/// Reads the single-expression profile without importing disk cache entries.
#[doc(hidden)]
pub fn decode_expression(ctx: &Ctx<'_>, bytes: &[u8]) -> Result<Expr, Error> {
    let contents = format::read(ctx, bytes)?;
    match contents.items.as_slice() {
        [(name, SavedItem::Value(Value::Expr(e)))]
            if name == "value"
                && contents.cache_entries.is_empty()
                && contents.symbols.is_empty() =>
        {
            Ok(*e)
        }
        _ => Err(crate::invalid(
            "expected a saved expression without cache entries",
        )),
    }
}

/// Decodes a save file into the context's workspace. Cache entries written
/// by this engine build are stored in the workspace's cache, if it has one.
pub fn load(ctx: &Ctx<'_>, bytes: &[u8]) -> Result<SavedWork, Error> {
    let contents = format::read(ctx, bytes)?;
    let imported = match workspace_cache(ctx) {
        Some(cache) => cache.disk().import(ctx, &contents.cache_entries),
        None => 0,
    };
    Ok(SavedWork {
        items: contents.items,
        engine_version: contents.engine_version,
        saved_at: contents.saved_at,
        cache_entries: contents.cache_entries.len(),
        cache_entries_imported: imported,
    })
}

fn workspace_cache<'w>(ctx: &Ctx<'w>) -> Option<&'w WorkspaceCache> {
    ctx.workspace()
        .result_cache()?
        .as_any()
        .downcast_ref::<WorkspaceCache>()
}
