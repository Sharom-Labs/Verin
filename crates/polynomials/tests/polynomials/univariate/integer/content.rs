//! Content and primitive part.

use verin_arithmetic::Integer;
use verin_polynomials::IntegerPolynomial;

use crate::support::{CASES, Generator, integer, polynomial, run};

#[test]
fn content_times_primitive_part_is_the_polynomial() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(130);
    for _ in 0..CASES {
        let factor = generator.coefficient(1);
        let p = generator.polynomial(5, 1).scale(&factor, &run).unwrap();
        let content = p.content(&run).unwrap();
        let primitive = p.primitive_part(&run).unwrap();
        assert!(content.signum() >= 0);
        assert_eq!(primitive.scale(&content, &run).unwrap(), p);
        if !p.is_zero() {
            assert_eq!(primitive.content(&run).unwrap(), Integer::ONE);
        }
    }
    assert_eq!(polynomial(&[-6, 9, -12]).content(&run).unwrap(), integer(3));
    assert_eq!(
        polynomial(&[-6, 9, -12]).primitive_part(&run).unwrap(),
        polynomial(&[-2, 3, -4])
    );
    assert_eq!(
        IntegerPolynomial::zero().content(&run).unwrap(),
        Integer::ZERO
    );
}
