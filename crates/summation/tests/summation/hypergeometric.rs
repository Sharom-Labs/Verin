use verin_summation::Limit;
use verin_summation::recurrence::check::satisfies;
use verin_summation::recurrence::hypergeometric::hypergeometric_solutions;
use verin_summation::sequence::Sequence;

use crate::support::{recurrence, with_functions};

/// Each solution is put into its recurrence.
fn assert_dimension(coefficients: &[&str], dimension: usize, limit: Option<Limit>) {
    with_functions(&[], |f, read| {
        let k = f.constants;
        let recurrence = recurrence(read, coefficients);
        let found = hypergeometric_solutions(k, &recurrence)?;
        assert_eq!(found.dimension(), dimension, "{coefficients:?}");
        assert_eq!(found.limit, limit, "{coefficients:?}");
        for term in found.basis(k)? {
            let from = term
                .singular_indices(k)?
                .last()
                .map_or(0, |index| index + 1);
            let sequence = Sequence {
                from,
                terms: vec![term],
            };
            let zero = Sequence {
                from,
                terms: Vec::new(),
            };
            assert!(satisfies(k, &recurrence, &zero, &sequence)?);
        }
        Ok(())
    });
}

/// `1` and `2ⁿ`.
#[test]
#[ignore = "slow: both solutions are put into the recurrence"]
fn powers_are_found() {
    assert_dimension(&["2", "-3", "1"], 2, None);
}

#[test]
#[ignore = "slow: every pair of factors"]
fn powers_and_factorials() {
    // 2ⁿ and n!, example 8.4.1 of A = B up to the index.
    assert_dimension(&["2*n*(n + 1)", "-(n^2 + 3*n - 2)", "n - 1"], 2, None);
}

/// `√2ⁿ` and `(-√2)ⁿ`.
#[test]
fn the_scale_can_be_an_algebraic_number() {
    assert_dimension(&["-2", "0", "1"], 2, None);
}

/// `√2ⁿ n!` and `(-√2)ⁿ n!`.
#[test]
#[ignore = "slow: factors beside an algebraic number"]
fn an_algebraic_scale_can_stand_beside_a_factorial() {
    assert_dimension(&["-2*(n + 1)*(n + 2)", "0", "1"], 2, None);
}

/// `1` and `1/n` are in one class, found from either of them.
#[test]
#[ignore = "slow: starts from either solution"]
fn rational_solutions_are_one_class() {
    with_functions(&[], |f, read| {
        // (S - 1) for 1, and the common multiple with n ↦ 1/n.
        let recurrence = recurrence(read, &["n", "-2*(n + 1)", "n + 2"]);
        let found = hypergeometric_solutions(f.constants, &recurrence)?;
        assert_eq!(found.classes.len(), 1);
        assert_eq!(found.classes[0].multipliers.len(), 2);
        Ok(())
    });
}

/// The numbers of involutions are no sums of hypergeometric terms: all
/// factors are linear, so that the search is exhaustive.
#[test]
fn a_search_with_linear_factors_is_exhaustive() {
    assert_dimension(&["-(n + 1)", "-1", "1"], 0, None);
}

/// Apéry's numbers for ζ(3).
#[test]
#[ignore = "slow: triple factors"]
fn a_search_with_triple_factors_is_exhaustive() {
    assert_dimension(
        &["(n + 1)^3", "-(2*n + 3)*(17*n^2 + 51*n + 39)", "(n + 2)^3"],
        0,
        None,
    );
}

/// With the factor `n² + 1`, solutions with `n + i` alone are not tried.
#[test]
fn irrational_factors_leave_the_answer_open() {
    assert_dimension(&["n^2 + 1", "-1", "1"], 0, Some(Limit::Factors));
}

/// For `a = 1` the solutions `1` and `aⁿ` are the same one, and `n` is
/// another.
#[test]
#[ignore = "slow: every pair of factors with a parameter"]
fn a_full_basis_with_parameters_keeps_its_limit() {
    with_functions(&["a"], |f, read| {
        let recurrence = recurrence(read, &["a", "-(1 + a)", "1"]);
        let found = hypergeometric_solutions(f.constants, &recurrence)?;
        assert_eq!(found.dimension(), 2);
        assert_eq!(found.limit, Some(Limit::Parameters));
        Ok(())
    });
}
