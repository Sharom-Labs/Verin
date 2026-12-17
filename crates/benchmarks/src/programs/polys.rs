//! SymPy's benchmark suite, `benchmarks/polys.py`: the workload ids of the
//! gcd (`algebra`), pseudo-remainder and subresultant
//! (`remainder_sequences`), and many-generator (`many_generators`)
//! programs.

use super::algebra as g;
use super::many_generators as m;
use super::remainder_sequences as r;
use crate::session::Program;

const POLYS: &str = "sympy-bench:benchmarks.polys:";

/// `benchmarks/polys.py`: each class's `time_op[k]` for its three sizes
/// times the implementations `expr`, `dense`, and `sparse` (`k = 3 * size
/// + implementation`), all three running the same Cedar program.
pub(crate) fn programs() -> Vec<(String, Program)> {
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
