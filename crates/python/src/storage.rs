//! Saving, loading, and the disk cache from Python. The Python layer
//! (`verin/_storage.py`) finds the values, writes and reads the files, and
//! builds the read-only mapping; this module converts values and calls
//! `verin-storage`.

use std::sync::Arc;

use pyo3::IntoPyObjectExt;
use pyo3::exceptions::PyTypeError;
use pyo3::prelude::*;
use pyo3::types::{PyBool, PyBytes, PyDict, PyList, PyString, PyTuple};
use verin::{Ctx, Error, Integer, Value};

use crate::workspaces::Workspace;
use verin_storage::{CacheStatus, DiskCache, SaveOptions, SavedItem, load, save};

fn process_cache() -> &'static Arc<DiskCache> {
    static PYTHON_CACHE: std::sync::OnceLock<Arc<DiskCache>> = std::sync::OnceLock::new();
    match option_env!("VERIN_PYTHON_SOURCE_STAMP") {
        Some(stamp) if !stamp.is_empty() => {
            PYTHON_CACHE.get_or_init(|| DiskCache::from_environment_with_source_stamp(stamp))
        }
        _ => verin_storage::process_cache(),
    }
}

use crate::conversion::{Handle, Output, python_integer};
use crate::engine;
use crate::expression::Expression;
use crate::workspaces;

/// A new workspace with the process's disk cache attached. Every workspace
/// the binding creates comes from here.
pub(crate) fn new_workspace() -> Arc<Workspace> {
    let workspace = verin::Workspace::new(verin::registry());
    process_cache().attach(&workspace);
    Arc::new(Workspace::new(workspace))
}

/// A Python value to save, converted without the engine.
enum Object {
    Expression(Handle),
    Integer(Integer),
    Ready(Value),
    List(Vec<Object>),
    Tuple(Vec<Object>),
    Mapping(Vec<(Object, Object)>),
}

impl Object {
    fn of(object: &Bound<'_, PyAny>, home: &Arc<Workspace>, depth: usize) -> PyResult<Object> {
        if depth > 64 {
            return Err(PyTypeError::new_err(
                "containers in this save file nest too deeply",
            ));
        }
        let all = |items: Bound<'_, PyAny>| -> PyResult<Vec<Object>> {
            items
                .try_iter()?
                .map(|item| Object::of(&item?, home, depth + 1))
                .collect()
        };
        if let Ok(expression) = object.cast::<Expression>() {
            return Ok(Object::Expression(Handle::of(expression.get(), home)));
        }
        if let Ok(flag) = object.cast::<PyBool>() {
            return Ok(Object::Ready(Value::Bool(flag.is_true())));
        }
        if let Some(integer) = python_integer(object)? {
            return Ok(Object::Integer(integer));
        }
        if let Ok(text) = object.cast::<PyString>() {
            return Ok(Object::Ready(Value::Text(text.to_str()?.to_owned())));
        }
        if object.is_none() {
            return Ok(Object::Ready(Value::Nothing));
        }
        if object.is_instance_of::<PyList>() {
            return Ok(Object::List(all(object.clone())?));
        }
        if object.is_instance_of::<PyTuple>() {
            return Ok(Object::Tuple(all(object.clone())?));
        }
        if let Ok(mapping) = object.cast::<PyDict>() {
            return mapping
                .iter()
                .map(|(key, value)| {
                    Ok((
                        Object::of(&key, home, depth + 1)?,
                        Object::of(&value, home, depth + 1)?,
                    ))
                })
                .collect::<PyResult<_>>()
                .map(Object::Mapping);
        }
        Err(PyTypeError::new_err(format!(
            "cannot save a {}; Verin saves its own values, and lists, tuples, and dictionaries \
             of them with ints, strings, booleans, and None",
            object.get_type().name()?
        )))
    }

    fn resolve(self, ctx: &Ctx<'_>) -> Result<SavedItem, Error> {
        let all = |items: Vec<Object>| -> Result<Vec<SavedItem>, Error> {
            items.into_iter().map(|item| item.resolve(ctx)).collect()
        };
        Ok(match self {
            Object::Expression(handle) => SavedItem::Value(Value::Expr(handle.resolve(ctx)?)),
            Object::Integer(value) => SavedItem::Value(Value::Integer(value)),
            Object::Ready(value) => SavedItem::Value(value),
            Object::List(items) => SavedItem::List(all(items)?),
            Object::Tuple(items) => SavedItem::Tuple(all(items)?),
            Object::Mapping(pairs) => SavedItem::Mapping(
                pairs
                    .into_iter()
                    .map(|(key, value)| Ok((key.resolve(ctx)?, value.resolve(ctx)?)))
                    .collect::<Result<_, Error>>()?,
            ),
        })
    }
}

/// A loaded item, with expression classes decided inside the engine call.
enum Loaded {
    Value(Output),
    List(Vec<Loaded>),
    Tuple(Vec<Loaded>),
    Mapping(Vec<(Loaded, Loaded)>),
}

impl Loaded {
    fn of(ctx: &Ctx<'_>, item: SavedItem) -> Result<Loaded, Error> {
        let all = |items: Vec<SavedItem>| -> Result<Vec<Loaded>, Error> {
            items
                .into_iter()
                .map(|item| Loaded::of(ctx, item))
                .collect()
        };
        Ok(match item {
            SavedItem::Value(value) => Loaded::Value(Output::of(ctx, value)?),
            SavedItem::List(items) => Loaded::List(all(items)?),
            SavedItem::Tuple(items) => Loaded::Tuple(all(items)?),
            SavedItem::Mapping(pairs) => Loaded::Mapping(
                pairs
                    .into_iter()
                    .map(|(key, value)| Ok((Loaded::of(ctx, key)?, Loaded::of(ctx, value)?)))
                    .collect::<Result<_, Error>>()?,
            ),
        })
    }

    fn into_python(self, py: Python<'_>, workspace: &Arc<Workspace>) -> PyResult<Py<PyAny>> {
        let all = |items: Vec<Loaded>| -> PyResult<Vec<Py<PyAny>>> {
            items
                .into_iter()
                .map(|item| item.into_python(py, workspace))
                .collect()
        };
        match self {
            Loaded::Value(output) => output.into_python(py, workspace),
            Loaded::List(items) => PyList::new(py, all(items)?)?.into_py_any(py),
            Loaded::Tuple(items) => PyTuple::new(py, all(items)?)?.into_py_any(py),
            Loaded::Mapping(pairs) => {
                let mapping = PyDict::new(py);
                for (key, value) in pairs {
                    mapping.set_item(
                        key.into_python(py, workspace)?,
                        value.into_python(py, workspace)?,
                    )?;
                }
                mapping.into_py_any(py)
            }
        }
    }
}

/// Encodes `values` under `names` in the current workspace. Returns the
/// bytes and the numbers of cache entries carried and left out.
#[pyfunction]
#[pyo3(signature = (names, values, include_cache))]
pub(crate) fn _save<'py>(
    py: Python<'py>,
    names: Vec<String>,
    values: Vec<Bound<'py, PyAny>>,
    include_cache: bool,
) -> PyResult<(Bound<'py, PyBytes>, usize, usize)> {
    let workspace = workspaces::current(py)?;
    let objects = values
        .iter()
        .map(|value| Object::of(value, &workspace, 0))
        .collect::<PyResult<Vec<_>>>()?;
    let options = SaveOptions {
        include_cache,
        ..SaveOptions::default()
    };
    let saved = engine::run(py, &workspace, move |ctx| {
        let items = names
            .into_iter()
            .zip(objects)
            .map(|(name, object)| Ok((name, object.resolve(ctx)?)))
            .collect::<Result<Vec<_>, Error>>()?;
        save(ctx, &items, &options)
    })?;
    Ok((
        PyBytes::new(py, &saved.bytes),
        saved.cache_entries,
        saved.cache_entries_left_out,
    ))
}

/// Decodes a save file into a fresh workspace (or, with `merge`, the
/// current one). Returns the names, the values, the engine version, the
/// save date in seconds, and the numbers of cache entries carried and
/// imported.
#[pyfunction]
#[pyo3(signature = (data, merge))]
#[allow(clippy::type_complexity)]
pub(crate) fn _load(
    py: Python<'_>,
    data: Vec<u8>,
    merge: bool,
) -> PyResult<(Vec<String>, Vec<Py<PyAny>>, String, u64, usize, usize)> {
    let workspace = if merge {
        workspaces::current(py)?
    } else {
        new_workspace()
    };
    let (names, items, version, date, carried, imported) =
        engine::run(py, &workspace, move |ctx| {
            let work = load(ctx, &data)?;
            let mut names = Vec::new();
            let mut items = Vec::new();
            for (name, item) in work.items() {
                names.push(name.clone());
                items.push(Loaded::of(ctx, item.clone())?);
            }
            Ok((
                names,
                items,
                work.engine_version.clone(),
                work.saved_at,
                work.cache_entries,
                work.cache_entries_imported,
            ))
        })?;
    let values = items
        .into_iter()
        .map(|item| item.into_python(py, &workspace))
        .collect::<PyResult<_>>()?;
    Ok((names, values, version, date, carried, imported))
}

/// Reconstructs a pickle in the current workspace, just like an explicit
/// merge. The pickle payload is data only; do not unpickle untrusted objects.
#[pyfunction]
pub(crate) fn _unpickle_expression(
    py: Python<'_>,
    data: &Bound<'_, PyBytes>,
) -> PyResult<Py<PyAny>> {
    let workspace = workspaces::current(py)?;
    let data = data.as_bytes().to_vec();
    let output = engine::run(py, &workspace, move |ctx| {
        let e = verin_storage::decode_expression(ctx, &data)?;
        Output::of(ctx, Value::Expr(e))
    })?;
    output.into_python(py, &workspace)
}

pub(crate) fn pickle_expression<'py>(
    py: Python<'py>,
    e: &Expression,
) -> PyResult<Bound<'py, PyBytes>> {
    let handle = e.handle;
    let data = engine::run(py, &e.workspace, move |ctx| {
        verin_storage::encode_expression(ctx, handle)
    })?;
    Ok(PyBytes::new(py, &data))
}

/// Turns the disk cache on or off for the whole process.
#[pyfunction]
pub(crate) fn use_cache(enabled: bool) {
    process_cache().set_enabled(enabled);
}

/// The cache's state ("active", "off", or "unavailable"), its directory,
/// the reason it is not active, and this process's hits, misses, and writes.
#[pyfunction]
#[allow(clippy::type_complexity)]
pub(crate) fn _cache_status(
    py: Python<'_>,
) -> (String, Option<String>, Option<String>, u64, u64, u64) {
    let status = py.detach(|| process_cache().status(&verin::registry()));
    let statistics = process_cache().statistics();
    let (state, directory, reason) = match status {
        CacheStatus::Active { directory, .. } => {
            ("active", Some(directory.display().to_string()), None)
        }
        CacheStatus::Off { reason } => ("off", None, Some(reason)),
        CacheStatus::Unavailable { reason } => ("unavailable", None, Some(reason)),
    };
    (
        state.to_string(),
        directory,
        reason,
        statistics.hits,
        statistics.misses,
        statistics.writes,
    )
}
