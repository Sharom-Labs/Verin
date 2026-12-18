use verin_linear_algebra::exact::berkowitz::characteristic_polynomial;

use super::{integer_matrix, rational, run};

#[test]
fn characteristic_polynomials_are_monic_with_trace_and_determinant() {
    let _test = verin_test_support::start();
    let run = run();
    let a = integer_matrix(2, 2, &[1, 2, 3, 4]);
    let coefficients = characteristic_polynomial(&a, &run).unwrap();
    assert_eq!(
        coefficients,
        [rational(1, 1), rational(-5, 1), rational(-2, 1)]
    );
    // [[2, 0, 0], [0, 3, 4], [0, 4, 9]]: (x − 2)(x² − 12x + 11).
    let b = integer_matrix(3, 3, &[2, 0, 0, 0, 3, 4, 0, 4, 9]);
    let coefficients = characteristic_polynomial(&b, &run).unwrap();
    assert_eq!(
        coefficients,
        [
            rational(1, 1),
            rational(-14, 1),
            rational(35, 1),
            rational(-22, 1)
        ]
    );
}
