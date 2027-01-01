use verin_summation::recurrence::constant_coefficients::constant_coefficient_solutions;
use verin_summation::recurrence::initial_values::{Problem, Solution, solve};
use verin_summation::sequence::{Sequence, Term};

use crate::support::{integers, recurrence, with_functions};

fn assert_values(coefficients: &[&str], initial: &[i64], expected: &[i64]) {
    with_functions(&[], |f, read| {
        let k = f.constants;
        let problem = Problem::homogeneous(recurrence(read, coefficients), 0, integers(k, initial));
        let Solution::Unique { values, sequence } = solve(k, &problem)? else {
            panic!("{coefficients:?}");
        };
        let mut all = values;
        all.extend(sequence.values(k, expected.len() - all.len())?);
        assert_eq!(all, integers(k, expected), "{coefficients:?}");
        Ok(())
    });
}

#[test]
#[ignore = "slow: values over a quadratic field"]
fn irrational_roots_give_integers() {
    // Fibonacci numbers
    assert_values(&["-1", "-1", "1"], &[0, 1], &[0, 1, 1, 2, 3, 5, 8, 13, 21]);
}

#[test]
#[ignore = "slow: an extension of degree three"]
fn cubic_roots_give_integers() {
    // Perrin numbers
    assert_values(
        &["-1", "-1", "0", "1"],
        &[3, 0, 2],
        &[3, 0, 2, 3, 2, 5, 5, 7, 10, 12],
    );
}

#[test]
fn a_double_root_brings_a_power_of_the_index() {
    // (1 + 2 n) 2ⁿ
    assert_values(&["4", "-4", "1"], &[1, 6], &[1, 6, 20, 56, 144]);
    with_functions(&[], |f, read| {
        let found =
            constant_coefficient_solutions(f.constants, &recurrence(read, &["4", "-4", "1"]))?
                .unwrap();
        assert_eq!(found.roots.len(), 1);
        assert_eq!(found.roots[0].1, 2);
        assert_eq!(found.basis.len(), 2);
        Ok(())
    });
}

/// `y(n+2) = 2 y(n+1)`: the first value is free, and no multiple of `2ⁿ`.
#[test]
fn the_root_zero_leaves_the_first_values_alone() {
    assert_values(&["0", "-2", "1"], &[7, 3], &[7, 3, 6, 12, 24]);
}

/// `y(n+2) - 5 y(n+1) + 6 y(n) = 2ⁿ` with the values 0 and 1 is
/// `2·3ⁿ - 2·2ⁿ - n 2ⁿ/2`.
#[test]
#[ignore = "slow: a right side beside two solutions"]
fn a_right_side_in_resonance() {
    with_functions(&[], |f, read| {
        let k = f.constants;
        let one = read("1").numerator;
        let right = Sequence {
            from: 0,
            terms: vec![Term::new(
                k,
                &integers(k, &[2])[0],
                one.clone(),
                one,
                &read("1"),
            )?],
        };
        let problem = Problem {
            recurrence: recurrence(read, &["6", "-5", "1"]),
            right,
            from: 0,
            values: [
                (0, integers(k, &[0])[0].clone()),
                (1, integers(k, &[1])[0].clone()),
            ]
            .into(),
        };
        let Solution::Unique { values, sequence } = solve(k, &problem)? else {
            panic!("no solution");
        };
        assert!(values.is_empty());
        assert_eq!(
            sequence.values(k, 8)?,
            integers(k, &[0, 1, 6, 26, 98, 342, 1138, 3670])
        );
        Ok(())
    });
}
