//! The save file format, tag `WORK`, version 3.
//!
//! After the 16-byte header, a value body
//! (`verin_format::ValueWriter`): the expression table (which
//! holds the published workspace symbols and the symbols the values use,
//! by name or fresh origin, decorations, and domain),
//! then
//!
//! 1. the engine version (string);
//! 2. the save date, in whole seconds since the Unix epoch;
//! 3. the symbol registry count, then references to the symbols in canonical order;
//! 4. the item count, then each item's name (string) and item;
//! 5. the cache entry count, then each entry as length-prefixed bytes: a
//!    complete `CACH` file, checked again when loaded.
//!
//! An item is a tag byte and its content: 0 a value (as in `STEP`), 1 a
//! list and 2 a tuple (count, then items), 3 a mapping (count, then key
//! and value items). Apart from the date, the same items always encode to
//! the same bytes.

use verin_format::{ValueReader, ValueWriter, body, header};
use verin_kernel::{Ctx, Error, Expr, NodeView};

use super::SavedItem;
use crate::invalid;

pub const WORK_TAG: [u8; 4] = *b"WORK";
pub const WORK_VERSION: u32 = 3;

pub(crate) struct Contents<'b> {
    pub(crate) engine_version: String,
    pub(crate) saved_at: u64,
    pub(crate) symbols: Vec<Expr>,
    pub(crate) items: Vec<(String, SavedItem)>,
    pub(crate) cache_entries: Vec<&'b [u8]>,
}

pub(crate) fn write(ctx: &Ctx<'_>, contents: &Contents<'_>) -> Result<Vec<u8>, Error> {
    let mut writer = ValueWriter::new(ctx).with_storage_nodes();
    writer.text(&contents.engine_version);
    writer.unsigned(contents.saved_at);
    writer.unsigned(contents.symbols.len() as u64);
    for &symbol in &contents.symbols {
        writer.expression(symbol)?;
    }
    writer.unsigned(contents.items.len() as u64);
    for (name, item) in &contents.items {
        writer.text(name);
        write_item(&mut writer, item)?;
    }
    writer.unsigned(contents.cache_entries.len() as u64);
    for entry in &contents.cache_entries {
        writer.bytes(entry);
    }
    let mut bytes = header(WORK_TAG, WORK_VERSION);
    bytes.extend_from_slice(&writer.finish());
    Ok(bytes)
}

fn write_item(writer: &mut ValueWriter<'_, '_>, item: &SavedItem) -> Result<(), Error> {
    match item {
        SavedItem::Value(value) => {
            writer.byte(0);
            writer.value(value)?;
        }
        SavedItem::List(items) | SavedItem::Tuple(items) => {
            writer.byte(if matches!(item, SavedItem::List(_)) {
                1
            } else {
                2
            });
            writer.unsigned(items.len() as u64);
            for item in items {
                write_item(writer, item)?;
            }
        }
        SavedItem::Mapping(pairs) => {
            writer.byte(3);
            writer.unsigned(pairs.len() as u64);
            for (key, value) in pairs {
                write_item(writer, key)?;
                write_item(writer, value)?;
            }
        }
    }
    Ok(())
}

pub(crate) fn read<'b>(ctx: &Ctx<'_>, bytes: &'b [u8]) -> Result<Contents<'b>, Error> {
    let (mut reader, has_registry) = match body(bytes, WORK_TAG, WORK_VERSION) {
        Ok(body) => (ValueReader::with_storage_nodes(ctx, body)?, true),
        Err(current) => match body(bytes, WORK_TAG, 2) {
            Ok(body) => (ValueReader::with_storage_nodes(ctx, body)?, false),
            Err(_) => {
                let previous = body(bytes, WORK_TAG, 1).map_err(|_| current)?;
                (ValueReader::new(ctx, previous)?, false)
            }
        },
    };
    let engine_version = reader.text()?;
    let saved_at = reader.unsigned()?;
    let mut symbols = Vec::new();
    if has_registry {
        let count = reader.length()?;
        symbols.reserve(count);
        for _ in 0..count {
            let symbol = reader.expression()?;
            if !matches!(ctx.view(symbol)?, NodeView::Symbol(_))
                || symbols
                    .last()
                    .is_some_and(|&previous| !ctx.compare(previous, symbol).is_lt())
            {
                return Err(invalid(
                    "expected a workspace symbol registry in canonical order",
                ));
            }
            symbols.push(symbol);
        }
    }
    let count = reader.length()?;
    let mut items = Vec::with_capacity(count);
    for _ in 0..count {
        let name = reader.text()?;
        let item = read_item(ctx, &mut reader, 0)?;
        items.push((name, item));
    }
    let count = reader.length()?;
    let cache_entries = (0..count)
        .map(|_| reader.bytes())
        .collect::<Result<_, _>>()?;
    reader.finish()?;
    Ok(Contents {
        engine_version,
        saved_at,
        symbols,
        items,
        cache_entries,
    })
}

/// Containers nest at most this deep, so damaged input cannot exhaust the
/// stack.
pub(super) const DEPTH_LIMIT: usize = verin_kernel::MAX_CONTAINER_DEPTH;

fn read_item(
    ctx: &Ctx<'_>,
    reader: &mut ValueReader<'_>,
    depth: usize,
) -> Result<SavedItem, Error> {
    let tag = reader.byte()?;
    if depth > DEPTH_LIMIT || (depth == DEPTH_LIMIT && tag != 0) {
        return Err(invalid("containers in this save file nest too deeply"));
    }
    let items = |reader: &mut ValueReader<'_>| -> Result<Vec<SavedItem>, Error> {
        let count = reader.length()?;
        (0..count)
            .map(|_| read_item(ctx, reader, depth + 1))
            .collect()
    };
    Ok(match tag {
        0 => SavedItem::Value(reader.nested_value(ctx, depth)?),
        1 => SavedItem::List(items(reader)?),
        2 => SavedItem::Tuple(items(reader)?),
        3 => {
            let count = reader.length()?;
            let mut pairs = Vec::with_capacity(count);
            for _ in 0..count {
                let key = read_item(ctx, reader, depth + 1)?;
                let value = read_item(ctx, reader, depth + 1)?;
                pairs.push((key, value));
            }
            SavedItem::Mapping(pairs)
        }
        tag => return Err(invalid(format!("item tag {tag} is unknown"))),
    })
}
