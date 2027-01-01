use verin_summation::Limit;
use verin_summation::recurrence::complete::complete_solutions;
use verin_summation::recurrence::local_types::{at_infinity, local_types};

use crate::support::{constant, recurrence, with_functions};

/// The bounds for each class, ascending.
fn bounds(coefficients: &[&str]) -> Vec<(i64, i64)> {
    let mut found = Vec::new();
    with_functions(&[], |f, read| {
        let types = local_types(f.constants, &recurrence(read, coefficients))?.unwrap();
        found = types.iter().map(|class| (class.low, class.high)).collect();
        found.sort_unstable();
        Ok(())
    });
    found
}

/// `2ⁿ` and `n!` have the growth 0 and 1 at the integers.
#[test]
fn growth_contains_that_of_the_solutions() {
    assert_eq!(
        bounds(&["2*n*(n + 1)", "-(n^2 + 3*n - 2)", "n - 1"]),
        [(0, 1)]
    );
}

#[test]
#[ignore = "slow: singularities of higher degree"]
fn growth_at_irrational_and_triple_singularities() {
    // 1 and Π (j² + 1): the class of i, and that of the integers
    assert_eq!(
        bounds(&["(n^2 + 1)*(n + 1)^2", "-(n^2 + n + 1)^2", "n^2"]),
        [(0, 0), (0, 1)]
    );
    assert_eq!(
        bounds(&["(n + 1)^3", "-(2*n + 3)*(17*n^2 + 51*n + 39)", "(n + 2)^3"]),
        [(-3, 3)]
    );
}

/// `a₀(n) y(n) = 0` has no solution but zero, and no class of singularities.
#[test]
fn a_recurrence_of_order_zero_has_no_types() {
    with_functions(&[], |f, read| {
        let recurrence = recurrence(read, &["n^2 + 1"]);
        assert_eq!(local_types(f.constants, &recurrence)?, Some(Vec::new()));
        assert!(at_infinity(f.constants, &recurrence)?.is_empty());
        let found = complete_solutions(f.constants, &recurrence)?;
        assert_eq!(found.solutions.dimension(), 0);
        assert_eq!(found.solutions.limit, None);
        Ok(())
    });
}

#[test]
fn leading_terms_at_infinity() {
    with_functions(&[], |f, read| {
        // r² - r + n² + 1 = 0 has r = c n (1 + …) with c² = -1.
        let found = at_infinity(f.constants, &recurrence(read, &["n^2 + 1", "-1", "1"]))?;
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].power, 1);
        assert_eq!(found[0].modulus, read("n^2 + 1").numerator);
        // d = -(1 + c)/2
        let next = found[0].next.as_ref().unwrap();
        assert_eq!(next.coefficients()[0], constant(read, "-1/2"));
        assert_eq!(next.coefficients()[1], constant(read, "-1/2"));
        Ok(())
    });
}

fn assert_complete(coefficients: &[&str], dimension: usize) {
    with_functions(&[], |f, read| {
        let found = complete_solutions(f.constants, &recurrence(read, coefficients))?;
        assert_eq!(found.solutions.dimension(), dimension);
        assert_eq!(found.solutions.limit, None);
        assert!(found.wider.is_none());
        Ok(())
    });
}

/// `a₀ = n² + 1` does not split, and the search is still exhaustive.
#[test]
fn solutions_of_order_one_are_complete() {
    assert_complete(&["-n", "1"], 1);
}

#[test]
#[ignore = "slow: a search at conjugate singularities"]
fn irrational_singularities_do_not_leave_the_answer_open() {
    assert_complete(&["n^2 + 1", "-1", "1"], 0);
}

#[test]
#[ignore = "slow: a search at singularities of higher degree"]
fn solutions_at_irrational_singularities_are_found() {
    assert_complete(&["(n^2 + 1)*(n + 1)^2", "-(n^2 + n + 1)^2", "n^2"], 2);
}

/// `Γ(n-i)` and `Γ(n+i)` have different exponents at `i` and `-i`.
#[test]
#[ignore = "slow: solutions over the Gaussian numbers"]
fn solutions_that_separate_conjugate_roots_need_a_wider_field() {
    with_functions(&[], |f, read| {
        let recurrence = recurrence(read, &["n^2 + 1", "-(2*n + 1)", "1"]);
        let found = complete_solutions(f.constants, &recurrence)?;
        assert_eq!(found.solutions.dimension(), 0);
        assert_eq!(found.solutions.limit, Some(Limit::Factors));
        let wider = found.wider.unwrap();
        assert_eq!(wider.modulus, read("n^2 + 1").numerator);
        assert_eq!(wider.solutions.dimension(), 2);
        assert_eq!(wider.solutions.limit, None);
        Ok(())
    });
}
