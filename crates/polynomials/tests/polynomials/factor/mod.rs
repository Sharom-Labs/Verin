mod cyclotomic;
mod products;
mod swinnerton_dyer;

use crate::support::{expired_run, integer, polynomial, rational, rational_polynomial, run};
use verin_polynomials::{IntegerPolynomial, PolynomialError, RationalPolynomial};

#[test]
fn constants_including_zero() {
    let _test = verin_test_support::start();
    let run = run();
    for value in [0, 1, -1, 17, -54] {
        let input = polynomial(&[value]);
        let result = input.factor(&run).unwrap();
        assert_eq!(result.content, integer(value));
        assert!(result.factors.is_empty());
        assert!(result.check(&input, &run).unwrap());
        let input = RationalPolynomial::constant(rational(value, 7));
        let result = input.factor(&run).unwrap();
        assert_eq!(result.content, rational(value, 7));
        assert!(result.factors.is_empty());
        assert!(result.check(&input, &run).unwrap());
    }
}

#[test]
fn signed_content_multiplicities_and_factor_order() {
    let _test = verin_test_support::start();
    let run = run();
    // -6 x (x-2)^2 (3x+1)^2
    let input = polynomial(&[0, -24, -120, -78, 180, -54]);
    let mut result = input.factor(&run).unwrap();
    assert_eq!(result.content, integer(-6));
    assert_eq!(
        result.factors,
        vec![
            (polynomial(&[-2, 1]), 2),
            (IntegerPolynomial::variable(), 1),
            (polynomial(&[1, 3]), 2)
        ]
    );
    assert!(result.check(&input, &run).unwrap());
    result.factors[0].1 = usize::MAX;
    assert!(!result.check(&input, &run).unwrap());
    result.content = integer(6);
    result.factors[0].1 = 2;
    assert!(!result.check(&input, &run).unwrap());
}

#[test]
fn rational_normalization() {
    let _test = verin_test_support::start();
    let run = run();
    // -3/7 (x - 1/2) (x + 2/3)
    let input = rational_polynomial(&[(1, 7), (-1, 14), (-3, 7)]);
    let mut result = input.factor(&run).unwrap();
    assert_eq!(result.content, rational(-3, 7));
    assert_eq!(
        result.factors,
        vec![
            (rational_polynomial(&[(-1, 2), (1, 1)]), 1),
            (rational_polynomial(&[(2, 3), (1, 1)]), 1)
        ]
    );
    assert!(result.check(&input, &run).unwrap());
    result.content = rational(3, 7);
    assert!(!result.check(&input, &run).unwrap());
}

#[test]
fn expired_runs_interrupt_search_and_check() {
    let _test = verin_test_support::start();
    let expired = expired_run();
    let input = polynomial(&[-1, 0, 1]);
    assert!(matches!(
        input.factor(&expired),
        Err(PolynomialError::Interrupted(_))
    ));
    let result = input.factor(&run()).unwrap();
    assert!(matches!(
        result.check(&input, &expired),
        Err(PolynomialError::Interrupted(_))
    ));
    let input = RationalPolynomial::from_integer_polynomial(&input);
    assert!(matches!(
        input.factor(&expired),
        Err(PolynomialError::Interrupted(_))
    ));
    let result = input.factor(&run()).unwrap();
    assert!(matches!(
        result.check(&input, &expired),
        Err(PolynomialError::Interrupted(_))
    ));
}
