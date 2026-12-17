//! The C surface, from the same declarations (the "Rust and C surface"
//! design): per operation an options struct with an init function, a typed
//! function `cedar_<name>(ctx, arguments..., options, result...)` returning
//! a status, and `cedar_<name>_lazy` for operations with a lazy form; plus
//! the operation descriptions the generic `cedar_operation_call` reads.
//!
//! Outputs: the Rust in `crates/c/src/generated/` (one file per area, like
//! the Rust API and the Python layer), and the header
//! `crates/c/include/cedar.h` (the hand-written core in `core.h` beside this
//! file, then an include of each area's `cedar/<area>.h`).

mod header;
mod names;
mod rust;
mod shapes;

use std::collections::BTreeSet;

use cedar_declarations::{Area, Operation};

use crate::OutputFile;

/// The hand-written core of the header: everything before the generated
/// operations.
pub const CORE_HEADER: &str = include_str!("core.h");

pub fn outputs(areas: &[(Area, Vec<&Operation>)]) -> Vec<OutputFile> {
    let mut files = rust::outputs(areas);
    files.push(OutputFile {
        path: header::PATH.to_owned(),
        contents: header::header(areas),
    });
    for (area, operations) in areas {
        files.push(OutputFile {
            path: format!("{}/{}.h", header::AREA_DIRECTORY, area.module_name()),
            contents: header::area_header(*area, operations),
        });
    }
    files
}

/// Problems with the C names of these operations: a collision with the
/// hand-written core or between two operations.
pub fn name_problems(operations: &[&Operation]) -> Vec<(String, String)> {
    let core = names::core_names();
    let mut seen = BTreeSet::new();
    let mut problems = Vec::new();
    for operation in operations {
        for name in names::all(operation) {
            if core.contains(&name) {
                problems.push((
                    operation.name.to_owned(),
                    format!(
                        "the C name `{name}` is already defined by the hand-written core of cedar.h"
                    ),
                ));
            } else if !seen.insert(name.clone()) {
                problems.push((
                    operation.name.to_owned(),
                    format!("the C name `{name}` is also generated for another operation"),
                ));
            }
        }
    }
    problems
}
