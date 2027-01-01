use verin_differential_equations::constant_system::{annihilates, characteristic_polynomial};
use verin_differential_equations::field::{Field, ParameterField};
use verin_differential_equations::system::{LinearSystem, solve};

use crate::support::{equation, parse, with_ctx, with_solver};

#[test]
fn a_matrix_satisfies_its_characteristic_polynomial() {
    with_ctx(|ctx| {
        let k = ParameterField::new(ctx, 0);
        let a = [[1, 2, 0], [-3, 1, 4], [0, 5, -2]]
            .iter()
            .map(|row| row.iter().map(|entry| k.integer(*entry)).collect())
            .collect::<Result<Vec<Vec<_>>, _>>()?;
        let p = characteristic_polynomial(&k, &a)?;
        assert_eq!(p.degree(), Some(3));
        assert!(annihilates(&k, &p, &a)?);
        Ok(())
    });
}

#[test]
fn a_rotation_is_solved() {
    assert_solved(&[(&[&["0", "1"], &["-1", "0"]], &["0", "0"])]);
}

#[test]
#[ignore = "slow: five systems"]
fn constant_systems_are_solved() {
    assert_solved(&[
        (&[&["1", "2"], &["2", "1"]], &["0", "0"]),
        (&[&["0", "1"], &["-1", "0"]], &["0", "0"]),
        // One eigenvector, with multiplicity two.
        (&[&["1", "1"], &["0", "1"]], &["0", "0"]),
        // Two, with multiplicity two: no power of x.
        (&[&["3", "0"], &["0", "3"]], &["0", "0"]),
        (&[&["0", "1"], &["-1", "0"]], &["x", "1"]),
    ]);
}

/// A matrix and the right side.
type Case<'a> = (&'a [&'a [&'a str]], &'a [&'a str]);

/// `solve` puts each family into the system before it returns it.
fn assert_solved(cases: &[Case<'_>]) {
    for &(matrix, right) in cases {
        with_ctx(|ctx| {
            equation(ctx, "p");
            let system = LinearSystem {
                x: parse(ctx, "x"),
                matrix: matrix
                    .iter()
                    .map(|row| row.iter().map(|entry| parse(ctx, entry)).collect())
                    .collect(),
                right: right.iter().map(|entry| parse(ctx, entry)).collect(),
                real: true,
            };
            let found = with_solver(ctx, |solver| solve(solver, &system))?;
            let families = found.unwrap_or_else(|outcome| panic!("{matrix:?}: {outcome:?}"));
            assert_eq!(families.len(), 1);
            assert_eq!(families[0].constants.len(), 2);
            Ok(())
        });
    }
}
