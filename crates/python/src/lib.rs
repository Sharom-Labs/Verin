//! The native Python extension `cedar._cedar`: one generic entry point
//! ([`call`](operations::call)) plus a small fixed set of fast paths
//! (operators, construction, printing). The rest of the Python API is the
//! generated layer in `python/cedar/_operations/`, copied onto `Expression`
//! by `cedar/__init__.py`.
//!
//! Every engine call goes through [`engine::run`]: it builds a `Run` from
//! the calling thread's settings, releases the GIL, and maps errors and
//! panics to the Python exception hierarchy. The operator fast paths use
//! [`engine::run_attached`], the same without releasing the GIL, and
//! `hash` reads the stored content hash without an engine call.

mod constructors;
mod conversion;
mod decorations;
mod engine;
mod errors;
mod expression;
mod operations;

use pyo3::prelude::*;

#[pymodule]
fn _cedar(module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add_class::<expression::Expression>()?;
    module.add_function(wrap_pyfunction!(constructors::symbol, module)?)?;
    module.add_function(wrap_pyfunction!(constructors::integer, module)?)?;
    module.add_function(wrap_pyfunction!(constructors::rational, module)?)?;
    module.add_function(wrap_pyfunction!(operations::call, module)?)?;
    Ok(())
}
