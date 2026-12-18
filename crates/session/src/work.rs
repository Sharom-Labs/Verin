//! Explicit labels (no host stack inspection), same WORK format as Python.
use super::{fields, invalid, list, number, text};
use cedar::{Ctx, Error, Value};
use cedar_storage::{SaveOptions, SavedItem};
use std::{
    fs,
    io::Write,
    path::Path,
    sync::atomic::{AtomicU64, Ordering},
};

fn io_error(err: std::io::Error) -> Error {
    invalid(
        "path",
        format!("check the save path and its permissions: {err}"),
    )
}

pub fn save(
    ctx: &Ctx<'_>,
    path: &str,
    labels: &Value,
    include_cache: bool,
) -> Result<Value, Error> {
    ctx.check()?;
    let expected = || invalid("labels", "pass a list of [name, value] pairs");
    let Value::List(labels) = labels else {
        return Err(expected());
    };
    let mut items = Vec::new();
    for pair in labels {
        let Value::List(pair) = pair else {
            return Err(expected());
        };
        let [Value::Text(name), value] = pair.as_slice() else {
            return Err(expected());
        };
        items.push((name.clone(), SavedItem::Value(value.clone())));
    }
    let saved = cedar_storage::save(
        ctx,
        &items,
        &SaveOptions {
            include_cache,
            ..Default::default()
        },
    )?;
    static SERIAL: AtomicU64 = AtomicU64::new(0);
    let path = Path::new(path);
    if path.file_name().is_none() {
        return Err(invalid("path", "supply the name of a save file"));
    }
    let tmp = path.with_file_name(format!(
        ".work-{}-{}",
        std::process::id(),
        SERIAL.fetch_add(1, Ordering::Relaxed)
    ));
    let mut output = fs::File::create_new(&tmp).map_err(io_error)?;
    let write = output.write_all(&saved.bytes);
    drop(output);
    if let Err(err) = write.and_then(|()| fs::rename(&tmp, path)) {
        let _ = fs::remove_file(tmp);
        return Err(io_error(err));
    }
    Ok(fields([
        ("captured", list(items.iter().map(|(n, _)| text(n)))),
        ("skipped", list([])),
        ("cache_entries", number(saved.cache_entries)),
        (
            "cache_entries_left_out",
            number(saved.cache_entries_left_out),
        ),
    ]))
}
fn value(item: &SavedItem) -> Value {
    match item {
        SavedItem::Value(v) => v.clone(),
        SavedItem::List(v) | SavedItem::Tuple(v) => list(v.iter().map(value)),
        SavedItem::Mapping(v) => list(v.iter().map(|(k, v)| list([value(k), value(v)]))),
    }
}
/// The destination is always explicit; use a new context on a new workspace
/// for isolation, or the existing one to merge (rejects conflicting symbols).
pub fn load(ctx: &Ctx<'_>, path: &str) -> Result<Value, Error> {
    ctx.check()?;
    let saved = cedar_storage::load(ctx, &fs::read(path).map_err(io_error)?)?;
    Ok(fields([
        (
            "items",
            list(saved.items().iter().map(|(k, v)| list([text(k), value(v)]))),
        ),
        ("engine_version", text(&saved.engine_version)),
        ("saved_at", number(saved.saved_at as usize)),
        ("cache_entries", number(saved.cache_entries)),
        (
            "cache_entries_imported",
            number(saved.cache_entries_imported),
        ),
    ]))
}
