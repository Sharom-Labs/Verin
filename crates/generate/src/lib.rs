//! Writes the typed Rust API, the Python layer, and the C surface (and
//! documentation skeletons and reachability tests) from the operation declarations.
//!
//! Run by `just generate`; `just generate --check` fails when the committed
//! output differs. Files are rewritten only when their content changes, so
//! unchanged outputs keep their modification times and trigger no rebuild,
//! and operation bodies are split by area. Adding an operation only changes
//! its area's files and any affected shared index or catalogue.

mod c;
mod documentation;
mod elementary;
mod files;
mod names;
mod python;
mod reachability;
mod rust;
mod session;

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use verin_declarations::{Area, Operation, Problem, validate};

pub use files::{GENERATED_DIRECTORIES, Mode, OutputFile, Report, synchronize};

/// Every output file for these declarations, or the rules they break.
///
/// Deterministic: the same declarations give byte-identical output.
pub fn generate(operations: &[&Operation]) -> Result<Vec<OutputFile>, Vec<Problem>> {
    let mut problems = validate(operations);
    problems.extend(mapping_problems(operations));
    if !problems.is_empty() {
        return Err(problems);
    }
    let areas: Vec<(Area, Vec<&Operation>)> = Area::ALL
        .iter()
        .map(|area| {
            (
                *area,
                operations
                    .iter()
                    .copied()
                    .filter(|operation| operation.area == *area)
                    .collect(),
            )
        })
        .filter(|(_, members): &(Area, Vec<&Operation>)| !members.is_empty())
        .collect();
    let mut files = rust::outputs(&areas);
    files.extend(python::outputs(&areas));
    files.push(elementary::output(operations));
    files.push(elementary::python_notation(operations));
    files.extend(c::outputs(&areas));
    files.extend(documentation::outputs(&areas));
    files.extend(reachability::outputs(&areas));
    files.extend(session::GENERATED.files.iter().cloned());
    files.sort_by(|a, b| a.path.cmp(&b.path));
    Ok(files)
}

/// Rules of the Rust mapping that the declaration format itself does not
/// know about.
fn mapping_problems(operations: &[&Operation]) -> Vec<Problem> {
    let mut problems = Vec::new();
    let mut type_names = BTreeSet::new();
    for operation in operations {
        let mut report = |message: String| {
            problems.push(Problem {
                operation: operation.name.to_owned(),
                message,
            });
        };
        let method = names::identifier(operation);
        if rust::CONTEXT_METHODS.contains(&method.as_str()) {
            report(format!(
                "`Ctx` already has a method `{method}`, which would shadow the operation"
            ));
        }
        if rust::result_has_choice(operation.result) {
            report("choice results are not supported yet: return text".to_owned());
        }
        for name in rust::generated_type_names(operation) {
            if !type_names.insert(name.clone()) {
                report(format!(
                    "the generated Rust type `{name}` is also generated for another operation"
                ));
            }
        }
    }
    for (operation, message) in c::name_problems(operations) {
        problems.push(Problem { operation, message });
    }
    problems
}

/// The repository this generator was built from.
pub fn default_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("..")
}

/// The command line: `verin-generate [--check] [--root <path>]`. Returns the
/// process exit code.
pub fn run(arguments: &[String], operations: &[&Operation]) -> u8 {
    let mut mode = Mode::Write;
    let mut root = default_root();
    let mut arguments = arguments.iter();
    while let Some(argument) = arguments.next() {
        match argument.as_str() {
            "--check" => mode = Mode::Check,
            "--root" => match arguments.next() {
                Some(path) => root = PathBuf::from(path),
                None => {
                    eprintln!("verin-generate: `--root` needs a path");
                    return 2;
                }
            },
            "--help" => {
                println!("usage: verin-generate [--check] [--root <path>]");
                println!("  --check   change nothing; fail if any generated file is out of date");
                println!(
                    "  --root    the repository root (default: the one this tool was built from)"
                );
                return 0;
            }
            other => {
                eprintln!(
                    "verin-generate: unknown argument `{other}`; the arguments are `--check`, `--root <path>`, and `--help`"
                );
                return 2;
            }
        }
    }
    let files = match generate(operations) {
        Ok(files) => files,
        Err(problems) => {
            for problem in problems {
                eprintln!("verin-generate: invalid declaration {problem}");
            }
            return 1;
        }
    };
    let report = match synchronize(&root, &files, mode) {
        Ok(report) => report,
        Err(error) => {
            eprintln!("verin-generate: {error}");
            return 1;
        }
    };
    match mode {
        Mode::Check if report.is_clean() => 0,
        Mode::Check => {
            for path in &report.changed {
                eprintln!("out of date: {path}");
            }
            for path in &report.stale {
                eprintln!("stale: {path}");
            }
            eprintln!(
                "verin-generate: generated files differ from the declarations; run `just generate`"
            );
            1
        }
        Mode::Write => {
            for path in &report.changed {
                println!("wrote {path}");
            }
            for path in &report.stale {
                println!("removed {path}");
            }
            println!(
                "verin-generate: {} written, {} removed, {} unchanged",
                report.changed.len(),
                report.stale.len(),
                report.unchanged
            );
            0
        }
    }
}
