//! SymPy's benchmark suite: `benchmarks/large_exprs.py`
//! (`TimeLargeExpressionOperations`): substitution, free symbols,
//! operation counts, and lifting repeated parts on equations of motion.
//!
//! The suite reads its 6 × 1 matrix from `eom.txt`, which has no license
//! and is not copied. It is the forcing vector of Kane's equations for a
//! cart carrying a five-link pendulum (cart position `q0`, link angles
//! `q1` to `q5`, speeds `u0` to `u5`, all functions of `t`; lengths `l0` to
//! `l4`, masses `m1` to `m5`, gravity `g`), and [`forcing_vector`] builds
//! it from that description: term for term the same expression (checked
//! against the file with SymPy: `srepr` equal for all six entries).
//! Setup follows the suite: `sym_matrix` substitutes `x0` to `x11` for
//! `q0(t)` to `u5(t)`, `long_expr` is the sum of its entries, and
//! `super_long_expr` is its first entry cubed and expanded.
//!
//! The Jacobian workload instead reads `eom.txt` from the local checkout
//! `VERIN_SYMPY_BENCHMARKS` names, with the functions already replaced by
//! `x0` to `x11`.

use verin::*;

use super::repeated::lifted_text;
use super::{function, integer, symbol, text};
use crate::session::{Program, Session};
use crate::srepr::{self, expression};
use verin_benchmark_harness::data::read_sympy_benchmarks_file;

const LARGE: &str = "sympy-bench:benchmarks.large_exprs:TimeLargeExpressionOperations.";

pub(crate) fn programs() -> Vec<(String, Program)> {
    let list: [(&str, Program); 6] = [
        ("time_subs[0]", substitution),
        (
            "time_jacobian_wrt_functions[0]",
            jacobian_with_respect_to_functions,
        ),
        (
            "time_manual_jacobian_wrt_functions[0]",
            manual_jacobian_with_respect_to_functions,
        ),
        ("time_cse[0]", lift_long_sum),
        ("time_free_symbols[0]", free_symbols_of_cube),
        ("time_count_ops[0]", operation_count_of_cube),
    ];
    list.iter()
        .map(|&(id, program)| (format!("{LARGE}{id}"), program))
        .collect()
}

const LINKS: usize = 5;

struct Setup {
    /// `q0(t)` to `q5(t)`, then `u0(t)` to `u5(t)`.
    functions: Vec<Expr>,
    /// `x0` to `x11`.
    symbols: Vec<Expr>,
    function_matrix: Expr,
}

fn setup(ctx: &Ctx<'_>) -> Result<Setup, Error> {
    let t = symbol(ctx, "t")?;
    let mut functions = Vec::with_capacity(2 * (LINKS + 1));
    for letter in ["q", "u"] {
        for index in 0..=LINKS {
            let head = function(ctx, &format!("{letter}{index}"))?;
            functions.push(ctx.apply(head, &[t])?);
        }
    }
    let symbols = (0..functions.len())
        .map(|index| symbol(ctx, &format!("x{index}")))
        .collect::<Result<Vec<_>, _>>()?;
    let function_matrix = forcing_vector(ctx, &functions)?;
    Ok(Setup {
        functions,
        symbols,
        function_matrix,
    })
}

fn product(ctx: &Ctx<'_>, factors: &[Expr]) -> Result<Expr, Error> {
    ctx.construct_builtin(BuiltinFunction::Multiply, factors)
}

/// The forcing vector: entry 0 is `sum over 1 <= i <= j <= 5` of
/// `l(i-1) m(j) u(i)^2 cos(q(i))`; entry `k` (1 to 5) is `sum over j >= k`
/// of `-g l(k-1) m(j) cos(q(k))`, plus, for each `i != k` and
/// `j >= max(i, k)`, `l(i-1) l(k-1) m(j) (sin(q(i)) cos(q(k)) - sin(q(k))
/// cos(q(i))) u(i)^2`, terms added in that order.
fn forcing_vector(ctx: &Ctx<'_>, functions: &[Expr]) -> Result<Expr, Error> {
    let (q, u) = functions.split_at(LINKS + 1);
    let length = |i: usize| symbol(ctx, &format!("l{i}"));
    let mass = |j: usize| symbol(ctx, &format!("m{j}"));
    let g = symbol(ctx, "g")?;
    let two = integer(ctx, 2)?;
    let minus_one = integer(ctx, -1)?;
    let sin = |e: Expr| ctx.construct_builtin(BuiltinFunction::Sin, &[e]);
    let cos = |e: Expr| ctx.construct_builtin(BuiltinFunction::Cos, &[e]);
    let mut rows = Vec::with_capacity(LINKS + 1);
    let mut first = integer(ctx, 0)?;
    for i in 1..=LINKS {
        for j in i..=LINKS {
            let term = product(
                ctx,
                &[length(i - 1)?, mass(j)?, ctx.power(u[i], two)?, cos(q[i])?],
            )?;
            first = ctx.add(first, term)?;
        }
    }
    rows.push(vec![first]);
    for k in 1..=LINKS {
        let mut entry = integer(ctx, 0)?;
        for j in k..=LINKS {
            let term = product(ctx, &[minus_one, g, length(k - 1)?, mass(j)?, cos(q[k])?])?;
            entry = ctx.add(entry, term)?;
        }
        for i in (1..=LINKS).filter(|&i| i != k) {
            let difference = ctx.add(
                ctx.multiply(sin(q[i])?, cos(q[k])?)?,
                product(ctx, &[minus_one, sin(q[k])?, cos(q[i])?])?,
            )?;
            for j in i.max(k)..=LINKS {
                let term = product(
                    ctx,
                    &[
                        length(i - 1)?,
                        length(k - 1)?,
                        mass(j)?,
                        difference,
                        ctx.power(u[i], two)?,
                    ],
                )?;
                entry = ctx.add(entry, term)?;
            }
        }
        rows.push(vec![entry]);
    }
    ctx.matrix(&rows, MatrixOptions::default())
}

fn replacements(setup: &Setup) -> Vec<(Expr, Expr)> {
    setup
        .functions
        .iter()
        .copied()
        .zip(setup.symbols.iter().copied())
        .collect()
}

fn symbol_matrix(ctx: &Ctx<'_>, setup: &Setup) -> Result<Expr, Error> {
    ctx.substitute(
        setup.function_matrix,
        &replacements(setup),
        SubstituteOptions::default(),
    )
}

/// The first entry of `sym_matrix`, cubed and expanded.
fn cube(ctx: &Ctx<'_>, setup: &Setup) -> Result<Expr, Error> {
    let matrix = symbol_matrix(ctx, setup)?;
    let first = ctx.entry(
        matrix,
        &Integer::ZERO,
        &Integer::ZERO,
        EntryOptions::default(),
    )?;
    ctx.force(ctx.expand(
        ctx.power(first, integer(ctx, 3)?)?,
        ExpandOptions::default(),
    )?)
}

/// `func_matrix.subs(dict(zip(funcs, syms)))`.
fn substitution(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let setup = setup(ctx)?;
    let pairs = replacements(&setup);
    let result = session
        .measure(|| ctx.substitute(setup.function_matrix, &pairs, SubstituteOptions::default()))?;
    text(ctx, result)
}

/// `cse(long_expr)`: the entries of `sym_matrix` added up.
fn lift_long_sum(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let setup = setup(ctx)?;
    let matrix = symbol_matrix(ctx, &setup)?;
    let mut long = integer(ctx, 0)?;
    for row in 0..=LINKS {
        let index = Integer::from_i64(row as i64);
        let entry = ctx.entry(matrix, &index, &Integer::ZERO, EntryOptions::default())?;
        long = ctx.add(long, entry)?;
    }
    let result = session.measure(|| ctx.lift_repeated(long, LiftRepeatedOptions::default()))?;
    lifted_text(ctx, &result)
}

/// `func_matrix.jacobian(funcs)`: with respect to the 12 calls
/// `q0(t)` to `u5(t)`, each an independent variable.
fn jacobian_with_respect_to_functions(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let setup = setup(ctx)?;
    let result = session.measure(|| {
        ctx.jacobian(
            setup.function_matrix,
            &setup.functions,
            JacobianOptions::default(),
        )
    })?;
    text(ctx, result)
}

/// `expr.diff(func)` for each of the 6 entries and each of the 12 calls:
/// 72 separate derivatives, as the original takes them.
fn manual_jacobian_with_respect_to_functions(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let setup = setup(ctx)?;
    let mut entries = Vec::with_capacity(LINKS + 1);
    for row in 0..=LINKS {
        let index = Integer::from_i64(row as i64);
        entries.push(ctx.entry(
            setup.function_matrix,
            &index,
            &Integer::ZERO,
            EntryOptions::default(),
        )?);
    }
    let derivatives = session.measure(|| -> Result<Vec<Expr>, Error> {
        let mut out = Vec::with_capacity(entries.len() * setup.functions.len());
        for &entry in &entries {
            for &call in &setup.functions {
                out.push(ctx.derivative(entry, call, DerivativeOptions::default())?);
            }
        }
        Ok(out)
    })?;
    let texts = derivatives
        .iter()
        .map(|&derivative| text(ctx, derivative))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(texts.join("; "))
}

/// `super_long_expr.free_symbols`.
fn free_symbols_of_cube(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let setup = setup(ctx)?;
    let e = cube(ctx, &setup)?;
    let result = session.measure(|| ctx.free_symbols(e, FreeSymbolsOptions::default()))?;
    let names = result
        .iter()
        .map(|&s| text(ctx, s))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(names.join(", "))
}

/// `super_long_expr.count_ops()`.
fn operation_count_of_cube(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let setup = setup(ctx)?;
    let e = cube(ctx, &setup)?;
    let result = session.measure(|| ctx.operation_count(e, OperationCountOptions::default()))?;
    Ok(result.to_decimal())
}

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
