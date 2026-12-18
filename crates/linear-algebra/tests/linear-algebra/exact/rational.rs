use crate::engine::Rational;
use verin_linear_algebra::exact::rational::{
    RationalMatrix, determinant, inverse, null_space, row_reduce,
};

use super::{integer_matrix, rational, rational_matrix, run};

#[test]
fn row_reduction_gives_pivots_and_a_transform() {
    let _test = verin_test_support::start();
    let run = run();
    let a = integer_matrix(3, 4, &[1, 2, 1, 0, 2, 4, 0, 2, 3, 6, 1, 2]);
    let reduction = row_reduce(&a, true, &run).unwrap();
    assert_eq!(reduction.pivots, [0, 2]);
    assert_eq!(
        reduction.reduced,
        integer_matrix(3, 4, &[1, 2, 0, 1, 0, 0, 1, -1, 0, 0, 0, 0])
    );
    let transform = reduction.transform.unwrap();
    assert_eq!(transform.multiply(&a, &run).unwrap(), reduction.reduced);
}

#[test]
fn inverse_of_a_rational_matrix() {
    let _test = verin_test_support::start();
    let run = run();
    let a = rational_matrix(2, 2, &[(1, 2), (1, 3), (1, 4), (1, 5)]);
    let inverse = inverse(&a, &run).unwrap().unwrap();
    assert_eq!(
        inverse,
        rational_matrix(2, 2, &[(12, 1), (-20, 1), (-15, 1), (30, 1)])
    );
    assert_eq!(
        a.multiply(&inverse, &run).unwrap(),
        RationalMatrix::identity(2)
    );
}

#[test]
fn singular_matrices_have_no_inverse() {
    let _test = verin_test_support::start();
    let a = integer_matrix(2, 2, &[1, 2, 2, 4]);
    assert!(inverse(&a, &run()).unwrap().is_none());
}

#[test]
fn null_space_vectors_are_read_off_the_free_columns() {
    let _test = verin_test_support::start();
    let run = run();
    let a = integer_matrix(2, 3, &[1, 2, 3, 2, 4, 6]);
    let reduction = row_reduce(&a, false, &run).unwrap();
    let basis = null_space(&reduction);
    assert_eq!(
        basis,
        vec![
            vec![rational(-2, 1), Rational::ONE, Rational::ZERO],
            vec![rational(-3, 1), Rational::ZERO, Rational::ONE],
        ]
    );
}

#[test]
fn determinants_clear_denominators_by_row() {
    let _test = verin_test_support::start();
    let a = rational_matrix(2, 2, &[(1, 2), (1, 3), (1, 4), (1, 5)]);
    assert_eq!(determinant(&a, &run()).unwrap(), rational(1, 60));
}
