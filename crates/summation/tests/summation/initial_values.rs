use verin_summation::Limit;
use verin_summation::difference_field::Tower;
use verin_summation::recurrence::first_order::solve_first_order;
use verin_summation::recurrence::initial_values::{Problem, Solution, solve};
use verin_summation::recurrence::{Recurrence, clear_denominators};
use verin_summation::sequence::{Sequence, Term};

use crate::support::{integers, recurrence, with_functions};

/// `(n-2) y(n+1) = (n+1)(n-2) y(n)` says nothing at `n = 2`: the value at 3
/// is free.
#[test]
#[ignore = "slow: solves beside a zero of the leading coefficient"]
fn a_zero_of_the_leading_coefficient_frees_a_value() {
    with_functions(&[], |f, read| {
        let k = f.constants;
        let recurrence = recurrence(read, &["-(n + 1)*(n - 2)", "n - 2"]);
        let problem = Problem::homogeneous(recurrence, 0, integers(k, &[1]));
        assert!(matches!(solve(k, &problem)?, Solution::Free { index: 3 }));
        Ok(())
    });
}

#[test]
fn a_common_zero_frees_a_value() {
    with_functions(&[], |f, read| {
        let k = f.constants;
        let recurrence = recurrence(read, &["2 - n", "n - 2"]);
        let problem = Problem::homogeneous(recurrence, 0, integers(k, &[1]));
        assert!(matches!(solve(k, &problem)?, Solution::Free { index: 3 }));
        Ok(())
    });
}

/// With a value at 3 the factorials start again from there.
#[test]
#[ignore = "slow: solves on both sides of the zero"]
fn a_solution_starts_again_at_a_free_value() {
    with_functions(&[], |f, read| {
        let k = f.constants;
        let recurrence = recurrence(read, &["-(n + 1)*(n - 2)", "n - 2"]);
        let mut problem = Problem::homogeneous(recurrence, 0, integers(k, &[1]));
        problem.values.insert(3, integers(k, &[12])[0].clone());
        let Solution::Unique { values, sequence } = solve(k, &problem)? else {
            panic!("no solution");
        };
        assert_eq!(values, integers(k, &[1, 1, 2]));
        assert_eq!(sequence.from, 3);
        assert_eq!(sequence.values(k, 4)?, integers(k, &[12, 48, 240, 1440]));
        Ok(())
    });
}

/// `(n-2) y(n+1) = y(n)` needs `y(2) = 0`, but `y(0) = 1` gives `1/2`.
#[test]
fn a_zero_of_the_leading_coefficient_can_exclude_every_solution() {
    with_functions(&[], |f, read| {
        let k = f.constants;
        let recurrence = recurrence(read, &["-1", "n - 2"]);
        let problem = Problem::homogeneous(recurrence, 0, integers(k, &[1]));
        assert!(matches!(
            solve(k, &problem)?,
            Solution::Impossible { index: 3 }
        ));
        Ok(())
    });
}

#[test]
fn values_that_contradict_the_recurrence_are_found() {
    with_functions(&[], |f, read| {
        let k = f.constants;
        let recurrence = recurrence(read, &["-1", "-1", "1"]);
        let problem = Problem::homogeneous(recurrence, 0, integers(k, &[0, 1, 1, 3]));
        assert!(matches!(
            solve(k, &problem)?,
            Solution::Impossible { index: 3 }
        ));
        Ok(())
    });
}

/// The involutions have no closed form of this kind, which is a theorem.
#[test]
fn a_recurrence_without_hypergeometric_solutions() {
    with_functions(&[], |f, read| {
        let k = f.constants;
        let recurrence = recurrence(read, &["-(n + 1)", "-1", "1"]);
        let problem = Problem::homogeneous(recurrence, 0, integers(k, &[1, 1]));
        assert!(matches!(
            solve(k, &problem)?,
            Solution::NoClosedForm { limit: None }
        ));
        Ok(())
    });
}

/// `y(n+1) = (n+1) y(n) + (-1)^(n+1)`, `y(0) = 1`: the derangements, as
/// `n!` times a sum that stays.
#[test]
fn recurrences_of_order_one_by_a_sum() {
    with_functions(&[], |f, read| {
        let k = f.constants;
        let one = read("1").numerator;
        let recurrence = recurrence(read, &["-(n + 1)", "1"]);
        let right = Sequence {
            from: 0,
            terms: vec![Term::new(
                k,
                &integers(k, &[-1])[0],
                one.clone(),
                one,
                &read("-1"),
            )?],
        };
        let mut tower = Tower::new(f, 0);
        let y = solve_first_order(&mut tower, &recurrence, &right, &integers(k, &[1])[0])?.unwrap();
        assert_eq!(tower.sums().len(), 1);
        assert!(tower.is_exhaustive());
        assert_eq!(tower.values(&y, 7)?, integers(k, &[1, 0, 1, 2, 9, 44, 265]));
        Ok(())
    });
}

/// `(S - 1)` after `z(n+1) = (n-5) z(n)`: the differences are zero from
/// index 6 on, so that a solution outside the span of `1` becomes constant.
#[test]
#[ignore = "slow: solves again after each value"]
fn a_solution_can_enter_the_span_late() {
    with_functions(&[], |f, read| {
        let k = f.constants;
        let recurrence = recurrence(read, &["n - 5", "-(n - 4)", "1"]);
        let problem = Problem::homogeneous(recurrence, 0, integers(k, &[0, 1]));
        let Solution::Unique { values, sequence } = solve(k, &problem)? else {
            panic!("no solution");
        };
        assert_eq!(values, integers(k, &[0, 1, -4, 16, -44, 76]));
        assert_eq!(sequence.values(k, 4)?, integers(k, &[-44, -44, -44, -44]));
        Ok(())
    });
}

/// Quotients `a (n+b)/(n+1)` and `(n+a)/(n+b+2)`: the search ends at the
/// work limit, and that is said.
#[test]
#[ignore = "slow: uses up the work of one problem"]
fn the_work_limit_leaves_the_answer_open() {
    with_functions(&["a", "b"], |f, read| {
        let k = f.constants;
        let (p, p2) = ("a*(n + b)/(n + 1)", "a*(n + 1 + b)/(n + 2)");
        let (q, q2) = ("(n + a)/(n + b + 2)", "(n + 1 + a)/(n + b + 3)");
        let coefficients = [
            read(&format!("({p})*({q})*({q2} - {p2})")),
            read(&format!("({p})*({p2}) - ({q})*({q2})")),
            read(&format!("{q} - {p}")),
        ];
        let (coefficients, _) = clear_denominators(f, &coefficients)?;
        let recurrence = Recurrence::new(coefficients)?;
        let problem = Problem::homogeneous(recurrence, 0, integers(k, &[1, 1]));
        let found = solve(k, &problem)?;
        assert!(
            matches!(
                found,
                Solution::NoClosedForm {
                    limit: Some(Limit::Work)
                }
            ),
            "{found:?}"
        );
        Ok(())
    });
}
