//! The C surface, from the same declarations (the "Rust and C surface"
//! design): per operation an options struct with an init function, a typed
//! function `verin_<name>(ctx, arguments..., options, result...)` returning
//! a status, and `verin_<name>_lazy` for operations with a lazy form; plus
//! the operation descriptions the generic `verin_operation_call` reads.
//!
//! Outputs: the Rust in `crates/c/src/generated/` (one file per area, like
//! the Rust API and the Python layer), and the header
//! `crates/c/include/verin.h` (the hand-written core in `core.h` beside this
//! file, then an include of each area's `verin/<area>.h`).

mod header;
pub(crate) mod names;
mod rust;
pub(crate) mod shapes;

use std::collections::BTreeSet;

use verin_declarations::{Area, Operation, Parameter};

use crate::OutputFile;

/// ABI order, with `None` marking the implicit common budget field.
fn option_layout(operation: &Operation) -> impl Iterator<Item = Option<&'static Parameter>> + '_ {
    operation
        .options()
        .filter(|p| !p.c_after_budget)
        .map(Some)
        .chain(operation.has_call_budget().then_some(None))
        .chain(operation.options().filter(|p| p.c_after_budget).map(Some))
}

/// The hand-written core of the header: everything before the generated
/// operations.
pub static CORE_HEADER: std::sync::LazyLock<String> = std::sync::LazyLock::new(|| {
    use verin_declarations::session::{SETTINGS, Setting};
    let mut limits = Vec::new();
    for &(name, kind) in SETTINGS {
        let argument = match kind {
            Setting::Seconds => "double seconds",
            Setting::Bytes => "uint64_t bytes",
            _ => continue,
        };
        limits.push(format!(
            "verin_status verin_context_set_{name}(verin_context* ctx, {argument});"
        ));
    }
    include_str!("core.h")
        .replace("/* generated limit setters */", &limits.join("\n"))
        .replace(
            "/* generated session services */",
            crate::session::GENERATED.header.trim_end(),
        )
});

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
            if core.contains(name.as_str()) {
                problems.push((
                    operation.name.to_owned(),
                    format!(
                        "the C name `{name}` is already defined by the hand-written core of verin.h"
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
