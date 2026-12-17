//! The Cedar programs of the workloads defined in `benchmarks/workloads/`,
//! keyed by workload id. Every definition has exactly one program here and
//! every program a definition (checked by the runner and by a test).

mod algebra;
mod core_arithmetic;
mod printing;

use cedar::*;

use crate::session::Program;

pub(crate) fn symbol(ctx: &Ctx<'_>, name: &str) -> Result<Expr, Error> {
    ctx.symbol(name, SymbolOptions::default())
}

pub(crate) fn integer(ctx: &Ctx<'_>, value: i64) -> Result<Expr, Error> {
    ctx.integer(Integer::from_i64(value))
}

/// The one-line text of a result, for checking.
pub(crate) fn text(ctx: &Ctx<'_>, expression: Expr) -> Result<String, Error> {
    ctx.to_text(expression, ToTextOptions::default())
}

const ARIT: &str = "sympy-bench:benchmarks.core.arit:";
const PRINTING: &str = "sympy-bench:benchmarks.printing:";
const EXPAND: &str = "sympy-bench:benchmarks.core.expand:";
const POLYS: &str = "sympy-bench:benchmarks.polys:";

/// Every program, by workload id.
pub fn programs() -> Vec<(String, Program)> {
    use core_arithmetic as a;
    use printing as p;
    let arithmetic: [(&str, Program); 13] = [
        ("Time_Arit.time_neg[0]", a::negate),
        ("Time_Arit.time_Add_x1[0]", a::add_symbol_one),
        ("Time_Arit.time_Add_1x[0]", a::add_one_symbol),
        ("Time_Arit.time_Add_xy[0]", a::add_two_symbols),
        ("Time_Arit.time_Add_xyz[0]", a::add_three_symbols),
        (
            "Time_Arit.time_Add_thousands[0]",
            a::add_to_five_thousand_terms,
        ),
        ("Time_Arit.time_Mul_xy[0]", a::multiply_two_symbols),
        ("Time_Arit.time_Mul_xyz[0]", a::multiply_three_symbols),
        ("Time_Arit.time_Div_xy[0]", a::divide_symbols),
        ("Time_Arit.time_Div_2y[0]", a::divide_two_by_symbol),
        ("Time_Arit.time_pow2[0]", a::power_two),
        ("Time_Arit.time_pow100[0]", a::power_hundred),
        ("Time_assumption.time_ncpow[0]", a::power_products_compare),
    ];
    let printing: [(&str, Program); 12] = [
        (
            "TimeNestedLogPrinting.time_str[0]",
            p::nested_logarithm_text_10,
        ),
        (
            "TimeNestedLogPrinting.time_str[1]",
            p::nested_logarithm_text_50,
        ),
        (
            "TimeNestedLogPrinting.time_str[2]",
            p::nested_logarithm_text_100,
        ),
        (
            "TimeNestedLogPrinting.time_latex[0]",
            p::nested_logarithm_latex_10,
        ),
        (
            "TimeNestedLogPrinting.time_latex[1]",
            p::nested_logarithm_latex_50,
        ),
        (
            "TimeNestedLogPrinting.time_latex[2]",
            p::nested_logarithm_latex_100,
        ),
        ("TimePolyPrintin.time_str[0]", p::binomial_text_10),
        ("TimePolyPrintin.time_str[1]", p::binomial_text_50),
        ("TimePolyPrintin.time_str[2]", p::binomial_text_500),
        ("TimePolyPrintin.time_latex[0]", p::binomial_latex_10),
        ("TimePolyPrintin.time_latex[1]", p::binomial_latex_50),
        ("TimePolyPrintin.time_latex[2]", p::binomial_latex_500),
    ];
    let prefixed = |prefix: &str, list: &[(&str, Program)]| {
        list.iter()
            .map(|&(id, program)| (format!("{prefix}{id}"), program))
            .collect::<Vec<_>>()
    };
    use algebra as g;
    let expand: [(&str, Program); 2] = [
        (
            "TimeExpand.time_expand_nothing_todo[0]",
            g::expand_nothing_to_do,
        ),
        ("TimeExpand.time_expand_arit[0]", g::expand_products),
    ];
    let gcd: [(&str, Program); 12] = [
        (
            "TimeGCD_LinearDenseQuadraticGCD.time_op[0]",
            g::gcd_linear_dense_1,
        ),
        (
            "TimeGCD_LinearDenseQuadraticGCD.time_op[3]",
            g::gcd_linear_dense_2,
        ),
        (
            "TimeGCD_LinearDenseQuadraticGCD.time_op[6]",
            g::gcd_linear_dense_3,
        ),
        (
            "TimeGCD_SparseGCDHighDegree.time_op[0]",
            g::gcd_sparse_high_degree_1,
        ),
        (
            "TimeGCD_SparseGCDHighDegree.time_op[3]",
            g::gcd_sparse_high_degree_3,
        ),
        (
            "TimeGCD_SparseGCDHighDegree.time_op[6]",
            g::gcd_sparse_high_degree_5,
        ),
        (
            "TimeGCD_QuadraticNonMonicGCD.time_op[0]",
            g::gcd_quadratic_non_monic_1,
        ),
        (
            "TimeGCD_QuadraticNonMonicGCD.time_op[3]",
            g::gcd_quadratic_non_monic_2,
        ),
        (
            "TimeGCD_QuadraticNonMonicGCD.time_op[6]",
            g::gcd_quadratic_non_monic_3,
        ),
        (
            "TimeGCD_SparseNonMonicQuadratic.time_op[0]",
            g::gcd_sparse_non_monic_1,
        ),
        (
            "TimeGCD_SparseNonMonicQuadratic.time_op[3]",
            g::gcd_sparse_non_monic_3,
        ),
        (
            "TimeGCD_SparseNonMonicQuadratic.time_op[6]",
            g::gcd_sparse_non_monic_5,
        ),
    ];
    let mut all = prefixed(ARIT, &arithmetic);
    all.extend(prefixed(PRINTING, &printing));
    all.extend(prefixed(EXPAND, &expand));
    all.extend(prefixed(POLYS, &gcd));
    all
}

/// The program of workload `id`.
pub fn program(id: &str) -> Option<Program> {
    programs()
        .into_iter()
        .find_map(|(candidate, program)| (candidate == id).then_some(program))
}
