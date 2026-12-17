//! The benchmark definition format (`benchmarks/` at the repository root):
//! workloads, the reference runs their stored numbers come from, and the
//! items still blocked on missing areas. Format version 1.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use serde_json::Value;

/// The format version this harness reads and writes.
pub const FORMAT: u64 = 1;

/// Where a workload comes from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Source {
    /// `sympy-benchmarks`, `sympy-tests`, `stackoverflow`, ...
    pub kind: String,
    /// Where the original lives, precise enough to find it again.
    pub pointer: String,
    /// The original's revision, where known.
    pub revision: Option<String>,
    pub license: String,
    /// Whether the original may be copied into this repository.
    pub redistributable: bool,
}

/// What a workload must produce, checked on every run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expected {
    /// The exact result text.
    Text(String),
    /// A long result: its length in bytes and FNV-1a 64-bit hash, with its
    /// first characters for humans.
    Digest {
        length: usize,
        fnv1a64: u64,
        start: String,
    },
}

impl Expected {
    /// Whether `result` is what was expected.
    pub fn matches(&self, result: &str) -> bool {
        match self {
            Expected::Text(text) => text == result,
            Expected::Digest {
                length, fnv1a64, ..
            } => result.len() == *length && fnv1a64_hash(result.as_bytes()) == *fnv1a64,
        }
    }

    /// Results longer than this are stored as a digest.
    pub const LONGEST_TEXT: usize = 200;

    /// The expectation to store for a verified `result`.
    pub fn of(result: &str) -> Expected {
        if result.len() <= Expected::LONGEST_TEXT {
            Expected::Text(result.to_string())
        } else {
            let mut end = 60;
            while !result.is_char_boundary(end) {
                end -= 1;
            }
            Expected::Digest {
                length: result.len(),
                fnv1a64: fnv1a64_hash(result.as_bytes()),
                start: result[..end].to_string(),
            }
        }
    }

    pub fn to_json(&self) -> Value {
        match self {
            Expected::Text(text) => serde_json::json!({ "text": text }),
            Expected::Digest {
                length,
                fnv1a64,
                start,
            } => serde_json::json!({
                "length": length,
                "fnv1a64": format!("{fnv1a64:016x}"),
                "start": start,
            }),
        }
    }
}

/// FNV-1a, 64 bits: enough to tell a changed long result, with no
/// dependency. Not a security hash.
pub fn fnv1a64_hash(bytes: &[u8]) -> u64 {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for &byte in bytes {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    hash
}

/// One stored number set from a reference system.
#[derive(Clone, Debug, PartialEq)]
pub struct Reference {
    /// The key of the reference run in `benchmarks/references.json`.
    pub run: String,
    pub instructions: Option<u64>,
    pub seconds: Option<f64>,
    /// Set when the reference did not finish (for example `timeout`).
    pub status: Option<String>,
}

/// A run of a reference system that numbers were stored from, once.
#[derive(Clone, Debug, PartialEq)]
pub struct ReferenceRun {
    pub key: String,
    /// `sympy`, `symrs`, later `mathematica`, `sage`.
    pub system: String,
    /// Version, commit, and date of the system measured, as recorded.
    pub version: Option<String>,
    pub commit: Option<String>,
    pub date: Option<String>,
    /// Harness instructions every stored number includes (a no-op item of
    /// the same harness), subtracted before comparing.
    pub floor_instructions: u64,
    /// Whether the stored seconds came from a quiet machine.
    pub quiet: bool,
    pub description: String,
}

/// One workload.
#[derive(Clone, Debug, PartialEq)]
pub struct Workload {
    pub id: String,
    pub title: String,
    pub source: Source,
    /// `rust` (the only language so far).
    pub language: String,
    /// The Rust function, for humans; the runner finds programs by id.
    pub function: String,
    pub translation: Option<String>,
    /// A file the program reads in setup, from a local checkout of a
    /// non-redistributable source (see [`crate::data`]): only its path is
    /// stored. Without the checkout, the workload is skipped.
    pub data: Option<String>,
    pub expected: Expected,
    /// By system name (`sympy`, `symrs`).
    pub references: BTreeMap<String, Reference>,
    /// The file it was defined in.
    pub file: PathBuf,
}

/// An item of the corpus that cannot be translated yet.
#[derive(Clone, Debug, PartialEq)]
pub struct Blocked {
    pub id: String,
    pub source: String,
    pub pointer: String,
    pub blocked_on: Vec<String>,
}

/// Everything under `benchmarks/`.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Definitions {
    pub workloads: Vec<Workload>,
    pub reference_runs: BTreeMap<String, ReferenceRun>,
    pub blocked: Vec<Blocked>,
    /// The areas items can be blocked on, with what each covers.
    pub areas: BTreeMap<String, String>,
}

fn text(value: &Value, field: &str, context: &str) -> Result<String, String> {
    value
        .get(field)
        .and_then(Value::as_str)
        .map(str::to_string)
        .ok_or_else(|| format!("{context}: missing text field {field:?}"))
}

fn optional_text(value: &Value, field: &str) -> Option<String> {
    value.get(field).and_then(Value::as_str).map(str::to_string)
}

fn check_format(value: &Value, context: &str) -> Result<(), String> {
    match value.get("format").and_then(Value::as_u64) {
        Some(FORMAT) => Ok(()),
        Some(other) => Err(format!(
            "{context}: format {other}, but this harness reads format {FORMAT}"
        )),
        None => Err(format!("{context}: no format version")),
    }
}

fn read_json(path: &Path) -> Result<Value, String> {
    let content = std::fs::read_to_string(path)
        .map_err(|error| format!("cannot read {}: {error}", path.display()))?;
    serde_json::from_str(&content).map_err(|error| format!("{}: {error}", path.display()))
}

fn parse_expected(value: &Value, context: &str) -> Result<Expected, String> {
    if let Some(text) = value.get("text").and_then(Value::as_str) {
        return Ok(Expected::Text(text.to_string()));
    }
    let length = value.get("length").and_then(Value::as_u64);
    let hash = value
        .get("fnv1a64")
        .and_then(Value::as_str)
        .and_then(|hex| u64::from_str_radix(hex, 16).ok());
    match (length, hash) {
        (Some(length), Some(fnv1a64)) => Ok(Expected::Digest {
            length: length as usize,
            fnv1a64,
            start: optional_text(value, "start").unwrap_or_default(),
        }),
        _ => Err(format!(
            "{context}: expected needs \"text\", or \"length\" and \"fnv1a64\""
        )),
    }
}

/// Parses one workload entry.
pub fn parse_workload(value: &Value, file: &Path) -> Result<Workload, String> {
    let id = text(value, "id", &file.display().to_string())?;
    let context = format!("{}: {id}", file.display());
    let source = value
        .get("source")
        .ok_or_else(|| format!("{context}: no source"))?;
    let program = value
        .get("program")
        .ok_or_else(|| format!("{context}: no program"))?;
    let mut references = BTreeMap::new();
    for (system, reference) in value
        .get("references")
        .and_then(Value::as_object)
        .into_iter()
        .flatten()
    {
        references.insert(
            system.clone(),
            Reference {
                run: text(reference, "run", &context)?,
                instructions: reference.get("instructions").and_then(Value::as_u64),
                seconds: reference.get("seconds").and_then(Value::as_f64),
                status: optional_text(reference, "status"),
            },
        );
    }
    Ok(Workload {
        title: text(value, "title", &context)?,
        source: Source {
            kind: text(source, "kind", &context)?,
            pointer: text(source, "pointer", &context)?,
            revision: optional_text(source, "revision"),
            license: text(source, "license", &context)?,
            redistributable: source
                .get("redistributable")
                .and_then(Value::as_bool)
                .ok_or_else(|| format!("{context}: source needs \"redistributable\""))?,
        },
        language: text(program, "language", &context)?,
        function: text(program, "function", &context)?,
        translation: optional_text(value, "translation"),
        data: optional_text(program, "data"),
        expected: parse_expected(
            value
                .get("expected")
                .ok_or_else(|| format!("{context}: no expected result"))?,
            &context,
        )?,
        references,
        file: file.to_path_buf(),
        id,
    })
}

/// Reads `benchmarks/` under `root`: every `workloads/*.json`,
/// `references.json`, and `blocked.json`, and checks them against each
/// other (unique ids, known reference runs, blocked items not defined).
pub fn load(root: &Path) -> Result<Definitions, String> {
    let directory = root.join("benchmarks");
    let mut definitions = Definitions::default();

    let references_path = directory.join("references.json");
    let references = read_json(&references_path)?;
    check_format(&references, &references_path.display().to_string())?;
    for (key, run) in references
        .get("runs")
        .and_then(Value::as_object)
        .into_iter()
        .flatten()
    {
        let context = format!("{}: {key}", references_path.display());
        definitions.reference_runs.insert(
            key.clone(),
            ReferenceRun {
                key: key.clone(),
                system: text(run, "system", &context)?,
                version: optional_text(run, "version"),
                commit: optional_text(run, "commit"),
                date: optional_text(run, "date"),
                floor_instructions: run
                    .get("floor")
                    .and_then(|floor| floor.get("instructions"))
                    .and_then(Value::as_u64)
                    .unwrap_or(0),
                quiet: run.get("quiet").and_then(Value::as_bool).unwrap_or(false),
                description: text(run, "description", &context)?,
            },
        );
    }

    let mut files: Vec<PathBuf> = std::fs::read_dir(directory.join("workloads"))
        .map_err(|error| format!("cannot list benchmarks/workloads: {error}"))?
        .filter_map(|entry| entry.ok().map(|entry| entry.path()))
        .filter(|path| {
            path.extension()
                .is_some_and(|extension| extension == "json")
        })
        .collect();
    files.sort();
    for file in files {
        let value = read_json(&file)?;
        check_format(&value, &file.display().to_string())?;
        for entry in value
            .get("workloads")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
        {
            definitions.workloads.push(parse_workload(entry, &file)?);
        }
    }

    let blocked_path = directory.join("blocked.json");
    let blocked = read_json(&blocked_path)?;
    check_format(&blocked, &blocked_path.display().to_string())?;
    for (area, description) in blocked
        .get("areas")
        .and_then(Value::as_object)
        .into_iter()
        .flatten()
    {
        definitions.areas.insert(
            area.clone(),
            description.as_str().unwrap_or_default().to_string(),
        );
    }
    for item in blocked
        .get("items")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
    {
        let context = blocked_path.display().to_string();
        definitions.blocked.push(Blocked {
            id: text(item, "id", &context)?,
            source: text(item, "source", &context)?,
            pointer: text(item, "pointer", &context)?,
            blocked_on: item
                .get("blocked_on")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
                .filter_map(|area| area.as_str().map(str::to_string))
                .collect(),
        });
    }
    definitions.validate()?;
    Ok(definitions)
}

impl Definitions {
    /// Checks the files against each other.
    pub fn validate(&self) -> Result<(), String> {
        let mut seen = std::collections::BTreeSet::new();
        for workload in &self.workloads {
            if !seen.insert(workload.id.as_str()) {
                return Err(format!("workload {} is defined twice", workload.id));
            }
            if workload.language != "rust" {
                return Err(format!(
                    "workload {}: program language {:?} is not supported yet",
                    workload.id, workload.language
                ));
            }
            for (system, reference) in &workload.references {
                let run = self.reference_runs.get(&reference.run).ok_or_else(|| {
                    format!(
                        "workload {}: unknown reference run {:?}",
                        workload.id, reference.run
                    )
                })?;
                if &run.system != system {
                    return Err(format!(
                        "workload {}: reference run {:?} measured {}, not {system}",
                        workload.id, reference.run, run.system
                    ));
                }
            }
        }
        for item in &self.blocked {
            if seen.contains(item.id.as_str()) {
                return Err(format!(
                    "{} is both a workload and blocked: remove it from blocked.json",
                    item.id
                ));
            }
            if item.blocked_on.is_empty() {
                return Err(format!("blocked item {} names no area", item.id));
            }
            for area in &item.blocked_on {
                if !self.areas.contains_key(area) {
                    return Err(format!(
                        "blocked item {}: unknown area {area:?} (add it to \"areas\")",
                        item.id
                    ));
                }
            }
        }
        Ok(())
    }

    /// Blocked items per area (an item blocked on several counts in each).
    pub fn blocked_counts(&self) -> BTreeMap<&str, usize> {
        let mut counts = BTreeMap::new();
        for item in &self.blocked {
            for area in &item.blocked_on {
                *counts.entry(area.as_str()).or_insert(0) += 1;
            }
        }
        counts
    }
}
