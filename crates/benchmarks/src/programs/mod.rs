//! The Cedar programs of the workloads defined in `benchmarks/workloads/`,
//! keyed by workload id. Every definition has exactly one program here and
//! every program a definition (checked by the runner and by a test).

mod algebra;
mod calculus;
mod core_arithmetic;
mod examples;
mod gait;
mod groebner;
mod integration;
mod large_expressions;
mod linear_algebra;
mod many_generators;
mod matrix_entries;
mod matrix_power;
mod matrix_solve;
mod matrix_spaces;
mod minimal;
mod printing;
mod pydy;
mod remainder_sequences;
mod repeated;
mod series;
mod solving;
mod transcendental;

use cedar::*;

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

const ARIT: &str = "sympy-bench:benchmarks.core.arit:";
const PRINTING: &str = "sympy-bench:benchmarks.printing:";
const EXPAND: &str = "sympy-bench:benchmarks.core.expand:";
const POLYS: &str = "sympy-bench:benchmarks.polys:";
const MATRICES: &str = "sympy-bench:slow_benchmarks.matrices:";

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
    let printing: [(&str, Program); 24] = [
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
        (
            "TimeNestedAtan2Printing.time_str[0]",
            p::nested_arctan2_text_2,
        ),
        (
            "TimeNestedAtan2Printing.time_str[1]",
            p::nested_arctan2_text_5,
        ),
        (
            "TimeNestedAtan2Printing.time_str[2]",
            p::nested_arctan2_text_10,
        ),
        (
            "TimeNestedAtan2Printing.time_latex[0]",
            p::nested_arctan2_latex_2,
        ),
        (
            "TimeNestedAtan2Printing.time_latex[1]",
            p::nested_arctan2_latex_5,
        ),
        (
            "TimeNestedAtan2Printing.time_latex[2]",
            p::nested_arctan2_latex_10,
        ),
        ("TimePolyPrintin.time_str[0]", p::binomial_text_10),
        ("TimePolyPrintin.time_str[1]", p::binomial_text_50),
        ("TimePolyPrintin.time_str[2]", p::binomial_text_500),
        ("TimePolyPrintin.time_latex[0]", p::binomial_latex_10),
        ("TimePolyPrintin.time_latex[1]", p::binomial_latex_50),
        ("TimePolyPrintin.time_latex[2]", p::binomial_latex_500),
        ("TimeMatrixPrinting.time_str[0]", p::matrix_text_10),
        ("TimeMatrixPrinting.time_str[1]", p::matrix_text_20),
        ("TimeMatrixPrinting.time_str[2]", p::matrix_text_30),
        ("TimeMatrixPrinting.time_latex[0]", p::matrix_latex_10),
        ("TimeMatrixPrinting.time_latex[1]", p::matrix_latex_20),
        ("TimeMatrixPrinting.time_latex[2]", p::matrix_latex_30),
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
    let mut all = prefixed(ARIT, &arithmetic);
    all.extend(prefixed(PRINTING, &printing));
    all.extend(prefixed(EXPAND, &expand));
    all.extend(polys());
    all.extend(matrices());
    all.extend(matrix_solve::programs());
    all.extend(matrix_power::programs());
    all.extend(matrix_spaces::programs());
    all.extend(matrix_entries::programs());
    all.extend(repeated::programs());
    all.extend(large_expressions::programs());
    all.extend(pydy::programs());
    all.extend(calculus_programs());
    all.extend(groebner::programs());
    all.extend(integration_programs());
    all.extend(series::programs());
    all.extend(solving::programs());
    all.push((
        "sympy-test:polys/numberfields/tests/test_minpoly.py::test_minpoly_issue_23677".into(),
        minimal::cubic_pair,
    ));
    all
}

/// `benchmarks/integrate.py` and `benchmarks/manualintegrate.py`.
fn integration_programs() -> Vec<(String, Program)> {
    use integration as i;
    const RISCH: &str = "sympy-bench:benchmarks.integrate:";
    const MANUAL: &str = "sympy-bench:benchmarks.manualintegrate:";
    let mut programs: Vec<(String, Program)> = vec![
        (
            format!("{RISCH}TimeIntegrationRisch02.time_doit[0]"),
            i::risch_logarithm_of_one,
        ),
        (
            format!("{RISCH}TimeIntegrationRisch02.time_doit_risch[0]"),
            i::risch_logarithm_of_one,
        ),
        (
            format!("{RISCH}TimeIntegrationRisch03.time_doit[0]"),
            i::risch_powers_of_logarithm_one,
        ),
        (
            format!("{RISCH}TimeIntegrationRisch03.time_doit_risch[0]"),
            i::risch_powers_of_logarithm_one,
        ),
        (
            format!("{MANUAL}TimeManualIntegrateSymbolicQuadratic.time_rational_quadratic[0]"),
            i::rational_quadratic,
        ),
        ("sympy-test:integrals/tests/test_manual.py::test_issue_9858".into(), transcendental::nested),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch01.time_doit[0]".into(), transcendental::risch::<1, 1, false>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch01.time_doit[1]".into(), transcendental::risch::<1, 10, false>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch01.time_doit[2]".into(), transcendental::risch::<1, 100, false>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch01.time_doit_risch[0]".into(), transcendental::risch::<1, 1, true>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch01.time_doit_risch[1]".into(), transcendental::risch::<1, 10, true>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch01.time_doit_risch[2]".into(), transcendental::risch::<1, 100, true>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch02.time_doit[1]".into(), transcendental::risch::<2, 10, false>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch02.time_doit[2]".into(), transcendental::risch::<2, 100, false>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch02.time_doit_risch[1]".into(), transcendental::risch::<2, 10, true>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch02.time_doit_risch[2]".into(), transcendental::risch::<2, 100, true>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch03.time_doit[1]".into(), transcendental::risch::<3, 10, false>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch03.time_doit[2]".into(), transcendental::risch::<3, 100, false>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch03.time_doit_risch[1]".into(), transcendental::risch::<3, 10, true>),
        ("sympy-bench:benchmarks.integrate:TimeIntegrationRisch03.time_doit_risch[2]".into(), transcendental::risch::<3, 100, true>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateCyclicParts.time_manualintegrate[0]".into(), transcendental::cyclic::<1>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateCyclicParts.time_manualintegrate[1]".into(), transcendental::cyclic::<2>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateCyclicParts.time_manualintegrate[2]".into(), transcendental::cyclic::<3>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateIBPChain.time_manualintegrate[0]".into(), transcendental::parts::<8>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateIBPChain.time_manualintegrate[1]".into(), transcendental::parts::<16>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateIBPChain.time_manualintegrate[2]".into(), transcendental::parts::<24>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateSubstitutionSearch.time_manualintegrate[0]".into(), transcendental::substitution::<0>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateSubstitutionSearch.time_manualintegrate[1]".into(), transcendental::substitution::<1>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateSubstitutionSearch.time_manualintegrate[2]".into(), transcendental::substitution::<2>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateSubstitutionSearch.time_manualintegrate[3]".into(), transcendental::substitution::<3>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateTrigPower.time_manualintegrate[0]".into(), transcendental::powers::<0>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateTrigPower.time_manualintegrate[1]".into(), transcendental::powers::<1>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateTrigPower.time_manualintegrate[2]".into(), transcendental::powers::<2>),
        ("sympy-bench:benchmarks.manualintegrate:TimeManualIntegrateTrigPower.time_manualintegrate[3]".into(), transcendental::powers::<3>),
    ];
    let polynomials: [Program; 3] = [
        i::polynomial_degree_10,
        i::polynomial_degree_30,
        i::polynomial_degree_60,
    ];
    for (index, program) in polynomials.into_iter().enumerate() {
        programs.push((
            format!("{MANUAL}TimeManualIntegratePolynomial.time_manualintegrate[{index}]"),
            program,
        ));
    }
    programs
}

/// `benchmarks/core/diff.py`.
fn calculus_programs() -> Vec<(String, Program)> {
    const DIFF: &str = "sympy-bench:benchmarks.core.diff:";
    vec![
        (
            format!("{DIFF}GriewankBabyExampleDerivatives.time_jacobian[0]"),
            calculus::griewank_baby as Program,
        ),
        (
            format!("{DIFF}GriewankLighthouseExampleDerivatives.time_jacobian[0]"),
            calculus::griewank_lighthouse as Program,
        ),
        (
            "sympy-bench:slow_benchmarks.core.diff:Gait2DDerivatives.time_jacobian[0]".to_string(),
            gait::gait_jacobian as Program,
        ),
        (
            "sympy-bench:benchmarks.large_exprs:TimeLargeExpressionOperations.time_jacobian_wrt_symbols[0]".to_string(),
            large_expressions::jacobian_with_respect_to_symbols as Program,
        ),
    ]
}

/// The program of workload `id`.
pub fn program(id: &str) -> Option<Program> {
    programs()
        .into_iter()
        .find_map(|(candidate, program)| (candidate == id).then_some(program))
}

/// `slow_benchmarks/matrices.py`: each class's `time_A` to `time_D`.
fn matrices() -> Vec<(String, Program)> {
    use linear_algebra as l;
    let classes: [(&str, [Program; 4]); 16] = [
        (
            "TimeDetBerkowitz",
            [
                l::determinant_a,
                l::determinant_b,
                l::determinant_c,
                l::determinant_d,
            ],
        ),
        (
            "TimeDetBareiss",
            [
                l::determinant_a,
                l::determinant_b,
                l::determinant_c,
                l::determinant_d,
            ],
        ),
        (
            "TimeDetLU",
            [
                l::determinant_a,
                l::determinant_b,
                l::determinant_c,
                l::determinant_d,
            ],
        ),
        (
            "TimeCharPoly",
            [
                l::characteristic_polynomial_a,
                l::characteristic_polynomial_b,
                l::characteristic_polynomial_c,
                l::characteristic_polynomial_d,
            ],
        ),
        (
            "TimeRREF",
            [
                l::row_reduce_a,
                l::row_reduce_b,
                l::row_reduce_c,
                l::row_reduce_d,
            ],
        ),
        ("TimeRank", [l::rank_a, l::rank_b, l::rank_c, l::rank_d]),
        (
            "TimeNullSpace",
            [
                l::null_space_a,
                l::null_space_b,
                l::null_space_c,
                l::null_space_d,
            ],
        ),
        (
            "TimeInvGE",
            [l::inverse_a, l::inverse_b, l::inverse_c, l::inverse_d],
        ),
        (
            "TimeInvLU",
            [l::inverse_a, l::inverse_b, l::inverse_c, l::inverse_d],
        ),
        (
            "TimeGaussJordanSolve",
            [l::solve_a, l::solve_b, l::solve_c, l::solve_d],
        ),
        (
            "TimeLUsolve",
            [l::solve_a, l::solve_b, l::solve_c, l::solve_d],
        ),
        (
            "TimeInvADJ",
            [l::inverse_a, l::inverse_b, l::inverse_c, l::inverse_d],
        ),
        (
            "TimeInvCH",
            [l::inverse_a, l::inverse_b, l::inverse_c, l::inverse_d],
        ),
        (
            "TimeInvLDL",
            [l::inverse_a, l::inverse_b, l::inverse_c, l::inverse_d],
        ),
        (
            "TimeCholeskySolve",
            [l::solve_a, l::solve_b, l::solve_c, l::solve_d],
        ),
        (
            "TimeLDLsolve",
            [l::solve_a, l::solve_b, l::solve_c, l::solve_d],
        ),
    ];
    let mut all = Vec::new();
    for (class, programs) in classes {
        for (letter, program) in ["A", "B", "C", "D"].iter().zip(programs) {
            all.push((format!("{MATRICES}{class}.time_{letter}[0]"), program));
        }
    }
    all
}

/// `benchmarks/polys.py`: each class's `time_op[k]` for its three sizes
/// times the implementations `expr`, `dense`, and `sparse` (`k = 3 * size
/// + implementation`), all three running the same Cedar program.
fn polys() -> Vec<(String, Program)> {
    use algebra as g;
    use remainder_sequences as r;
    let classes: [(&str, [Program; 3]); 11] = [
        (
            "TimeGCD_LinearDenseQuadraticGCD",
            [
                g::gcd_linear_dense_1,
                g::gcd_linear_dense_2,
                g::gcd_linear_dense_3,
            ],
        ),
        (
            "TimeGCD_SparseGCDHighDegree",
            [
                g::gcd_sparse_high_degree_1,
                g::gcd_sparse_high_degree_3,
                g::gcd_sparse_high_degree_5,
            ],
        ),
        (
            "TimeGCD_QuadraticNonMonicGCD",
            [
                g::gcd_quadratic_non_monic_1,
                g::gcd_quadratic_non_monic_2,
                g::gcd_quadratic_non_monic_3,
            ],
        ),
        (
            "TimeGCD_SparseNonMonicQuadratic",
            [
                g::gcd_sparse_non_monic_1,
                g::gcd_sparse_non_monic_3,
                g::gcd_sparse_non_monic_5,
            ],
        ),
        (
            "TimeGCD_GaussInt",
            [
                g::gcd_gaussian_integer_1,
                g::gcd_gaussian_integer_2,
                g::gcd_gaussian_integer_3,
            ],
        ),
        (
            "TimePREM_LinearDenseQuadraticGCD",
            [
                r::pseudo_remainder_linear_dense_1,
                r::pseudo_remainder_linear_dense_3,
                r::pseudo_remainder_linear_dense_5,
            ],
        ),
        (
            "TimePREM_QuadraticNonMonicGCD",
            [
                r::pseudo_remainder_quadratic_non_monic_1,
                r::pseudo_remainder_quadratic_non_monic_3,
                r::pseudo_remainder_quadratic_non_monic_5,
            ],
        ),
        (
            "TimeSUBRESULTANTS_LinearDenseQuadraticGCD",
            [
                r::subresultants_linear_dense_1,
                r::subresultants_linear_dense_2,
                r::subresultants_linear_dense_3,
            ],
        ),
        (
            "TimeSUBRESULTANTS_SparseGCDHighDegree",
            [
                r::subresultants_sparse_high_degree_1,
                r::subresultants_sparse_high_degree_3,
                r::subresultants_sparse_high_degree_5,
            ],
        ),
        (
            "TimeSUBRESULTANTS_QuadraticNonMonicGCD",
            [
                r::subresultants_quadratic_non_monic_1,
                r::subresultants_quadratic_non_monic_2,
                r::subresultants_quadratic_non_monic_3,
            ],
        ),
        (
            "TimeSUBRESULTANTS_SparseNonMonicQuadratic",
            [
                r::subresultants_sparse_non_monic_1,
                r::subresultants_sparse_non_monic_3,
                r::subresultants_sparse_non_monic_5,
            ],
        ),
    ];
    let mut all = Vec::new();
    use many_generators as m;
    let many: [(&str, [Program; 4]); 2] = [
        (
            "time_create_poly",
            [m::degree_1, m::degree_10, m::degree_100, m::degree_500],
        ),
        (
            "time_is_linear",
            [
                m::is_linear_1,
                m::is_linear_10,
                m::is_linear_100,
                m::is_linear_500,
            ],
        ),
    ];
    for (method, programs) in many {
        for (index, program) in programs.into_iter().enumerate() {
            all.push((
                format!("{POLYS}TimePolyManyGens.{method}[{index}]"),
                program,
            ));
        }
    }
    for (class, programs) in classes {
        for (size, program) in programs.into_iter().enumerate() {
            for implementation in 0..3 {
                let index = 3 * size + implementation;
                all.push((format!("{POLYS}{class}.time_op[{index}]"), program));
            }
        }
    }
    all
}
