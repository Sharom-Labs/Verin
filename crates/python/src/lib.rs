//! The native Python extension `verin._verin`: one generic entry point
//! ([`call`](operations::call)) plus a small fixed set of fast paths
//! (operators, comparisons, construction, printing), the class tree, and
//! the settings and workspace scopes. The rest of the Python API is the
//! generated layer in `python/verin/_operations/`, copied onto the classes
//! by `verin/__init__.py`.
//!
//! Every engine call goes through [`engine::run`]: it builds a `Run` from
//! the settings in effect, releases the GIL, and maps errors, panics, and
//! Ctrl-C to the Python exception hierarchy.

mod callbacks;
mod classes;
mod computation;
mod condition;
mod constructors;
mod conversion;
mod decorations;
mod engine;
mod errors;
mod expression;
mod functions;
mod interrupts;
mod numeric_comparison;
mod operations;
mod operators;
mod panics;
mod recording;
mod scopes;
mod settings;
mod storage;
mod suggest;
mod thread;
mod workspaces;

use pyo3::prelude::*;

#[pyfunction]
fn _elementary_name_hint(name: &str) -> Option<&'static str> {
    verin_hints::elementary_name(name)
}

#[pymodule]
fn _verin(module: &Bound<'_, PyModule>) -> PyResult<()> {
    panics::install();
    module.add_function(wrap_pyfunction!(_elementary_name_hint, module)?)?;
    module.add_class::<expression::Expression>()?;
    module.add_class::<classes::_LazyExpression>()?;
    module.add_class::<classes::_LazyMatrix>()?;
    module.add_class::<classes::_LazySolution>()?;
    module.add_class::<classes::_LazyRowReduction>()?;
    module.add_class::<classes::_LazySubspace>()?;
    module.add_class::<classes::SeriesExpansion>()?;
    module.add_class::<classes::MathSequence>()?;
    module.add_class::<classes::Subspace>()?;
    module.add_class::<classes::RowReduction>()?;
    module.add_class::<classes::Eigenspace>()?;
    module.add_class::<classes::MatrixDecomposition>()?;
    module.add_class::<classes::EigenDecomposition>()?;
    module.add_class::<classes::JordanDecomposition>()?;
    module.add_class::<classes::HessenbergDecomposition>()?;
    module.add_class::<classes::SchurDecomposition>()?;
    module.add_class::<classes::PolarDecomposition>()?;
    module.add_class::<classes::SVDDecomposition>()?;
    module.add_class::<classes::SmithDecomposition>()?;
    module.add_class::<classes::HermiteDecomposition>()?;
    module.add_class::<classes::RankDecomposition>()?;
    module.add_class::<classes::QRDecomposition>()?;
    module.add_class::<classes::CholeskyDecomposition>()?;
    module.add_class::<classes::LUDecomposition>()?;
    module.add_class::<classes::LDLDecomposition>()?;
    module.add_class::<classes::_LazySeriesExpansion>()?;
    module.add_class::<computation::StepIterator>()?;
    module.add_class::<classes::Number>()?;
    module.add_class::<classes::NamedConstant>()?;
    module.add_class::<classes::Integer>()?;
    module.add_class::<classes::Rational>()?;
    module.add_class::<classes::Float>()?;
    module.add_class::<classes::Approximation>()?;
    module.add_class::<classes::ComplexInterval>()?;
    module.add_class::<classes::NoLimit>()?;
    module.add_class::<classes::Rule>()?;
    module.add_class::<classes::Symbol>()?;
    module.add_class::<classes::Function>()?;
    module.add_class::<classes::SequencePatternVariable>()?;
    module.add_class::<classes::FunctionCall>()?;
    module.add_class::<classes::Operator>()?;
    module.add_class::<classes::Condition>()?;
    module.add_class::<classes::SetExpression>()?;
    module.add_class::<classes::Interval>()?;
    module.add_class::<classes::FiniteSet>()?;
    module.add_class::<classes::ImageSet>()?;
    module.add_class::<classes::InfiniteValue>()?;
    module.add_class::<classes::Matrix>()?;
    module.add_class::<classes::Vector>()?;
    module.add_class::<classes::Covector>()?;
    module.add_class::<classes::Point>()?;
    module.add_class::<classes::Frame>()?;
    module.add_class::<classes::Coordinates>()?;
    module.add_class::<classes::Curve>()?;
    module.add_class::<classes::Transform>()?;
    module.add_class::<classes::AffineTransform>()?;
    module.add_class::<classes::Rotation>()?;
    module.add_class::<classes::RigidTransform>()?;
    module.add_class::<classes::PolynomialRing>()?;
    module.add_class::<classes::RingElement>()?;
    module.add_class::<classes::Indeterminate>()?;
    module.add_class::<classes::Solution>()?;
    module.add_class::<classes::OffsetScale>()?;
    module.add_class::<settings::PythonSettings>()?;
    module.add_class::<recording::PythonRecording>()?;
    module.add_function(wrap_pyfunction!(recording::_first_refuted, module)?)?;
    module.add_class::<workspaces::PythonWorkspace>()?;
    module.add_function(wrap_pyfunction!(constructors::rational, module)?)?;
    module.add_function(wrap_pyfunction!(constructors::construct, module)?)?;
    module.add_function(wrap_pyfunction!(constructors::_panic, module)?)?;
    module.add_function(wrap_pyfunction!(operations::call, module)?)?;
    module.add_function(wrap_pyfunction!(operations::_defer, module)?)?;
    module.add_function(wrap_pyfunction!(operations::_defer_unary, module)?)?;
    module.add_function(wrap_pyfunction!(operations::_unary_deferred, module)?)?;
    module.add_function(wrap_pyfunction!(settings::settings, module)?)?;
    module.add_function(wrap_pyfunction!(interrupts::_mark_main_thread, module)?)?;
    module.add_function(wrap_pyfunction!(interrupts::_close_wakeup, module)?)?;
    module.add_function(wrap_pyfunction!(interrupts::_read_signals, module)?)?;
    module.add_function(wrap_pyfunction!(interrupts::_open_wakeup, module)?)?;
    module.add_function(wrap_pyfunction!(
        interrupts::_reset_interrupt_after_fork,
        module
    )?)?;
    module.add_function(wrap_pyfunction!(interrupts::_set_test_interrupt, module)?)?;
    module.add_function(wrap_pyfunction!(storage::_save, module)?)?;
    module.add_function(wrap_pyfunction!(storage::_load, module)?)?;
    module.add_function(wrap_pyfunction!(storage::_unpickle_expression, module)?)?;
    module.add_function(wrap_pyfunction!(storage::use_cache, module)?)?;
    module.add_function(wrap_pyfunction!(storage::_cache_status, module)?)?;
    Ok(())
}
