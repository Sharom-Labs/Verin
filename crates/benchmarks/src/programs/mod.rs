//! The Verin programs of the workloads defined in `benchmarks/workloads/`,
//! keyed by workload id. Every definition has exactly one program here and
//! every program a definition (checked by the runner and by a test).

mod algebra;
mod calculus;
mod core_arithmetic;
mod everyday;

mod examples;
mod gait;
mod groebner;
mod integration;
mod large_expressions;
mod limits;
mod linear_algebra;
mod many_generators;
mod matrix_entries;
mod matrix_power;
mod matrix_solve;
mod matrix_spaces;
mod minimal;
mod modular_gcd;
mod numeric;

mod polys;
mod printing;
mod pydy;
mod remainder_sequences;
mod repeated;
mod series;
mod simplification;
mod solving;
mod transcendental;

use verin::*;

use crate::session::Program;

pub(crate) fn symbol(ctx: &Ctx<'_>, name: &str) -> Result<Expr, Error> {
    ctx.symbol(name, SymbolOptions::default())
}

/// `Function(name)`: the undefined function `name` of any number of
/// complex arguments with complex values, as SymPy's `Function(name)`.
pub(crate) fn function(ctx: &Ctx<'_>, name: &str) -> Result<Expr, Error> {
    let registry = ctx.registry();
    let named = |name: &str| {
        registry
            .function(name)
            .ok_or_else(|| Error::new(ErrorKind::Internal, format!("{name} is not registered")))
    };
    let complexes = ctx.construct(named("Complexes")?, &[])?;
    let any = ctx.construct_builtin(BuiltinFunction::Tuple, &[])?;
    let space = ctx.construct(named("Functions")?, &[complexes, any])?;
    ctx.symbol(
        name,
        SymbolOptions {
            domain: Some(space),
            ..SymbolOptions::default()
        },
    )
}

pub(crate) fn integer(ctx: &Ctx<'_>, value: i64) -> Result<Expr, Error> {
    ctx.integer(Integer::from_i64(value))
}

/// The one-line text of a result, for checking.
pub(crate) fn text(ctx: &Ctx<'_>, expression: Expr) -> Result<String, Error> {
    ctx.to_text(expression, ToTextOptions::default())
}

/// A module's programs, by workload id.
type Programs = fn() -> Vec<(String, Program)>;

/// Every program module's workloads, one line each, sorted. A new module
/// adds its `mod` line above and its line here; its workload ids live in
/// its own `programs()`.
const MODULES: &[Programs] = &[
    algebra::programs,
    calculus::programs,
    core_arithmetic::programs,
    everyday::programs,

    groebner::programs,
    integration::programs,
    large_expressions::programs,
    limits::programs,
    linear_algebra::programs,
    matrix_entries::programs,
    matrix_power::programs,
    matrix_solve::programs,
    matrix_spaces::programs,
    minimal::programs,
    modular_gcd::programs,
    numeric::programs,
    polys::programs,
    printing::programs,
    pydy::programs,
    repeated::programs,
    series::programs,
    simplification::programs,
    solving::programs,
    transcendental::programs,
];

/// Every program, by workload id.
pub fn programs() -> Vec<(String, Program)> {
    MODULES.iter().flat_map(|programs| programs()).collect()
}

/// `list` with each id prefixed.
pub(crate) fn prefixed(prefix: &str, list: &[(&str, Program)]) -> Vec<(String, Program)> {
    list.iter()
        .map(|&(id, program)| (format!("{prefix}{id}"), program))
        .collect()
}

/// The program of workload `id`.
pub fn program(id: &str) -> Option<Program> {
    programs()
        .into_iter()
        .find_map(|(candidate, program)| (candidate == id).then_some(program))
}
