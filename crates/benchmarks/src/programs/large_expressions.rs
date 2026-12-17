//! SymPy's benchmark suite, `benchmarks/large_exprs.py`
//! (`TimeLargeExpressionOperations`): equations of motion read from the
//! suite's `benchmarks/eom.txt` (not redistributable: read from the local
//! checkout `CEDAR_SYMPY_BENCHMARKS` names). Setup reads the matrix with
//! the functions `q0(t) .. q5(t), u0(t) .. u5(t)` already replaced by the
//! symbols `x0 .. x11`, as the original's setup does with `subs`.

use cedar::*;

use super::text;
use crate::data::read_sympy_benchmarks_file;
use crate::session::Session;
use crate::srepr::{self, expression};

fn setup_error(message: String) -> Error {
    Error::new(ErrorKind::Internal, message)
}

/// `q_i(t)` is `x_i` and `u_i(t)` is `x_(6 + i)`.
fn function_symbol(ctx: &Ctx<'_>, name: &str, _: &[Expr]) -> Result<Expr, String> {
    let (offset, index) = match name.split_at(1) {
        ("q", index) => (0, index),
        ("u", index) => (6, index),
        _ => return Err(format!("unexpected function {name}")),
    };
    let index: usize = index
        .parse()
        .map_err(|_| format!("unexpected function {name}"))?;
    ctx.symbol(&format!("x{}", offset + index), SymbolOptions::default())
        .map_err(|error| error.message)
}

/// `sym_matrix.jacobian(syms)`.
pub fn jacobian_with_respect_to_symbols(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let source = read_sympy_benchmarks_file("benchmarks/eom.txt").map_err(setup_error)?;
    let item = srepr::read(ctx, &source, &function_symbol).map_err(setup_error)?;
    let matrix = expression(&item).map_err(setup_error)?;
    let mut symbols = Vec::with_capacity(12);
    for index in 0..12 {
        symbols.push(ctx.symbol(&format!("x{index}"), SymbolOptions::default())?);
    }
    let result = session.measure(|| ctx.jacobian(matrix, &symbols, JacobianOptions::default()))?;
    text(ctx, result)
}
