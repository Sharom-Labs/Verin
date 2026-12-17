//! SymPy's benchmark suite, `slow_benchmarks/core/diff.py`:
//! `Gait2DDerivatives`, the 18 × 42 Jacobian of the discretized equations
//! of motion of the Gait2D model of human gait.
//!
//! The suite's `dis_eom.txt` and `partials.txt` have no license and are
//! not copied: setup reads them (`srepr`) from the local checkout named by
//! `CEDAR_SYMPY_BENCHMARKS`. Every symbol is read as real: they are the
//! model's generalized coordinates, speeds, torques, time step, and
//! physical constants, which the Gait2D model (and its generated C code)
//! treats as real numbers; the 156 `Abs` calls are the ground-contact
//! terms `|q| - q`, meaningful only for real `q`. Over the complex
//! numbers `|q|` has no derivative at all.

use cedar::*;

use super::text;
use crate::session::Session;
use crate::srepr::{self, Item, expression};
use cedar_benchmark_harness::data::read_sympy_benchmarks_file;

fn setup_error(message: String) -> Error {
    Error::new(ErrorKind::Internal, message)
}

fn no_functions(_: &Ctx<'_>, name: &str, _: &[Expr]) -> Result<Expr, String> {
    Err(format!("unexpected function {name}"))
}

/// `A.jacobian(x)`.
pub fn gait_jacobian(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let reals = ctx.parse("Reals", ParseOptions::default())?;
    let read = |path: &str| -> Result<Item, Error> {
        let source = read_sympy_benchmarks_file(path).map_err(setup_error)?;
        srepr::read_in(ctx, &source, &no_functions, Some(reals)).map_err(setup_error)
    };
    let equations = read("slow_benchmarks/core/artifacts/dis_eom.txt")?;
    let equations = expression(&equations).map_err(setup_error)?;
    let Item::List(variables) = read("slow_benchmarks/core/artifacts/partials.txt")? else {
        return Err(setup_error("partials.txt is not a tuple".to_string()));
    };
    let variables = variables
        .iter()
        .map(expression)
        .collect::<Result<Vec<_>, _>>()
        .map_err(setup_error)?;
    let result =
        session.measure(|| ctx.jacobian(equations, &variables, JacobianOptions::default()))?;
    text(ctx, result)
}
