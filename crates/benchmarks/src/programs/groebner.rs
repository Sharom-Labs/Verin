//! Gröbner bases from SymPy's own suite (BSD licensed):
//! `sympy/polys/benchmarks/bench_groebnertools.py` (graph coloring) and the
//! benchmark tests of `sympy/polys/tests/test_groebnertools.py` (minimal
//! polynomial, Katsura 3 and 4, Czichowski, cyclic 4), each in the orders
//! SymPy tests.

use cedar::*;

use super::{symbol, text};
use crate::session::Session;

fn parse(ctx: &Ctx<'_>, source: &str) -> Result<Expr, Error> {
    ctx.parse(source, ParseOptions::default())
}

fn basis(
    session: &Session<'_, '_>,
    polynomials: &[&str],
    variables: &[&str],
    order: GroebnerBasisOrder,
) -> Result<String, Error> {
    let ctx = session.ctx();
    let polynomials = polynomials
        .iter()
        .map(|source| parse(ctx, source))
        .collect::<Result<Vec<_>, _>>()?;
    let variables = variables
        .iter()
        .map(|name| symbol(ctx, name))
        .collect::<Result<Vec<_>, _>>()?;
    let options = GroebnerBasisOptions {
        order,
        ..Default::default()
    };
    let result = session.measure(|| ctx.groebner_basis(&polynomials, &variables, options))?;
    let printed = result
        .into_iter()
        .map(|e| text(ctx, e))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(printed.join("; "))
}

const VERTICES: [&str; 12] = [
    "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12",
];

/// The edges of SymPy's 12-vertex graph; the 24th is `(x3, x4)`.
const EDGES: [(usize, usize); 24] = [
    (1, 2),
    (2, 3),
    (1, 4),
    (1, 6),
    (1, 12),
    (2, 5),
    (2, 7),
    (3, 8),
    (3, 10),
    (4, 11),
    (4, 9),
    (5, 6),
    (6, 7),
    (7, 8),
    (8, 9),
    (9, 10),
    (10, 11),
    (11, 12),
    (5, 12),
    (5, 9),
    (6, 10),
    (7, 11),
    (8, 12),
    (3, 4),
];

/// Three-colorings of the graph's first `edges` edges: `x^3 = 1` at each
/// vertex and `x^2 + x y + y^2 = 0` along each edge.
fn coloring(session: &Session<'_, '_>, edges: usize) -> Result<String, Error> {
    let mut polynomials: Vec<String> = VERTICES.iter().map(|x| format!("{x}**3 - 1")).collect();
    for &(a, b) in &EDGES[..edges] {
        polynomials.push(format!("x{a}**2 + x{a}*x{b} + x{b}**2"));
    }
    let sources: Vec<&str> = polynomials.iter().map(String::as_str).collect();
    basis(
        session,
        &sources,
        &VERTICES,
        GroebnerBasisOrder::Lexicographic,
    )
}

pub fn coloring_23_edges(session: &Session<'_, '_>) -> Result<String, Error> {
    coloring(session, 23)
}

pub fn coloring_24_edges(session: &Session<'_, '_>) -> Result<String, Error> {
    coloring(session, 24)
}

pub fn minimal_polynomial(session: &Session<'_, '_>) -> Result<String, Error> {
    basis(
        session,
        &["x**3 + x + 1", "y**2 + y + 1", "(x + y)*z - (x**2 + y)"],
        &["x", "y", "z"],
        GroebnerBasisOrder::Lexicographic,
    )
}

const KATSURA_3: [&str; 3] = [
    "x0 + 2*x1 + 2*x2 - 1",
    "x0**2 + 2*x1**2 + 2*x2**2 - x0",
    "2*x0*x1 + 2*x1*x2 - x1",
];

pub fn katsura_3_lexicographic(session: &Session<'_, '_>) -> Result<String, Error> {
    basis(
        session,
        &KATSURA_3,
        &["x0", "x1", "x2"],
        GroebnerBasisOrder::Lexicographic,
    )
}

pub fn katsura_3_graded(session: &Session<'_, '_>) -> Result<String, Error> {
    basis(
        session,
        &KATSURA_3,
        &["x0", "x1", "x2"],
        GroebnerBasisOrder::GradedLexicographic,
    )
}

const KATSURA_4: [&str; 4] = [
    "x0 + 2*x1 + 2*x2 + 2*x3 - 1",
    "x0**2 + 2*x1**2 + 2*x2**2 + 2*x3**2 - x0",
    "2*x0*x1 + 2*x1*x2 + 2*x2*x3 - x1",
    "x1**2 + 2*x0*x2 + 2*x1*x3 - x2",
];

pub fn katsura_4_lexicographic(session: &Session<'_, '_>) -> Result<String, Error> {
    basis(
        session,
        &KATSURA_4,
        &["x0", "x1", "x2", "x3"],
        GroebnerBasisOrder::Lexicographic,
    )
}

pub fn katsura_4_graded(session: &Session<'_, '_>) -> Result<String, Error> {
    basis(
        session,
        &KATSURA_4,
        &["x0", "x1", "x2", "x3"],
        GroebnerBasisOrder::GradedLexicographic,
    )
}

const CZICHOWSKI: [&str; 2] = [
    "9*x**8 + 36*x**7 - 32*x**6 - 252*x**5 - 78*x**4 + 468*x**3 + 288*x**2 - 108*x + 9",
    "(-72 - 72*t)*x**7 + (-256 - 252*t)*x**6 + (192 + 192*t)*x**5 + (1280 + 1260*t)*x**4 + (312 + 312*t)*x**3 + (-404*t)*x**2 + (-576 - 576*t)*x + 96 + 108*t",
];

pub fn czichowski_lexicographic(session: &Session<'_, '_>) -> Result<String, Error> {
    basis(
        session,
        &CZICHOWSKI,
        &["x", "t"],
        GroebnerBasisOrder::Lexicographic,
    )
}

pub fn czichowski_graded(session: &Session<'_, '_>) -> Result<String, Error> {
    basis(
        session,
        &CZICHOWSKI,
        &["x", "t"],
        GroebnerBasisOrder::GradedLexicographic,
    )
}

const CYCLIC_4: [&str; 4] = [
    "a + b + c + d",
    "a*b + a*d + b*c + b*d",
    "a*b*c + a*b*d + a*c*d + b*c*d",
    "a*b*c*d - 1",
];

pub fn cyclic_4_lexicographic(session: &Session<'_, '_>) -> Result<String, Error> {
    basis(
        session,
        &CYCLIC_4,
        &["a", "b", "c", "d"],
        GroebnerBasisOrder::Lexicographic,
    )
}

pub fn cyclic_4_graded(session: &Session<'_, '_>) -> Result<String, Error> {
    basis(
        session,
        &CYCLIC_4,
        &["a", "b", "c", "d"],
        GroebnerBasisOrder::GradedLexicographic,
    )
}

/// Every program, by workload id.
pub(crate) fn programs() -> Vec<(String, crate::session::Program)> {
    const BENCH: &str = "sympy-bench:sympy.polys.benchmarks.bench_groebnertools:";
    const TEST: &str = "sympy-test:polys/tests/test_groebnertools.py::";
    let list: [(String, crate::session::Program); 11] = [
        (
            format!("{BENCH}time_vertex_color_12_vertices_23_edges"),
            coloring_23_edges,
        ),
        (
            format!("{BENCH}time_vertex_color_12_vertices_24_edges"),
            coloring_24_edges,
        ),
        (
            format!("{TEST}test_benchmark_minpoly[lex]"),
            minimal_polynomial,
        ),
        (
            format!("{TEST}test_benchmark_katsura_3[lex]"),
            katsura_3_lexicographic,
        ),
        (
            format!("{TEST}test_benchmark_katsura_3[grlex]"),
            katsura_3_graded,
        ),
        (
            format!("{TEST}test_benchmark_katsura_4[lex]"),
            katsura_4_lexicographic,
        ),
        (
            format!("{TEST}test_benchmark_katsura_4[grlex]"),
            katsura_4_graded,
        ),
        (
            format!("{TEST}test_benchmark_czichowski[lex]"),
            czichowski_lexicographic,
        ),
        (
            format!("{TEST}test_benchmark_czichowski[grlex]"),
            czichowski_graded,
        ),
        (
            format!("{TEST}test_benchmark_cyclic_4[lex]"),
            cyclic_4_lexicographic,
        ),
        (
            format!("{TEST}test_benchmark_cyclic_4[grlex]"),
            cyclic_4_graded,
        ),
    ];
    list.into_iter().collect()
}
