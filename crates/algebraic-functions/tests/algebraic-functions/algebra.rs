//! Towers of algebraic functions in the input's own monomials.

use verin_algebraic_functions::{Algebra, Error, Extension, Fraction, RationalField};
use verin_execution::Run;

use crate::support::q;

#[test]
#[ignore = "slow: two roots"]
fn a_nested_root_satisfies_its_equation() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // u = √x and v = √(x + u); the monomials are 1, u, v, u v.
    let nested = Algebra::new(
        &k,
        &[
            Extension::root(&k, 2, vec![q(&k, &[0, 1], &[1])]),
            Extension::root(&k, 2, vec![q(&k, &[0, 1], &[1]), q(&k, &[1], &[1])]),
        ],
    )
    .unwrap();
    assert_eq!(nested.dimension(), 4);
    let v = nested.monomial(&k, 2);
    let mut radicand = nested.zero(&k);
    radicand[0] = q(&k, &[0, 1], &[1]);
    radicand[1] = q(&k, &[1], &[1]);
    assert_eq!(nested.multiply(&k, &v, &v).unwrap(), radicand);
    // 2 v v′ = 1 + 1/(2 u) = 1 + u/(2 x).
    let slope = nested.derivative(&k, &v).unwrap();
    let product = nested.multiply(&k, &v, &slope).unwrap();
    let mut expected = nested.zero(&k);
    expected[0] = q(&k, &[1], &[2]);
    expected[1] = q(&k, &[1], &[0, 4]);
    assert_eq!(product, expected);
}

#[test]
fn the_derivative_of_a_root_of_an_equation() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // y² + y + x = 0: (2 y + 1) y′ = −1.
    let quadratic = Algebra::new(
        &k,
        &[Extension {
            degree: 2,
            power: vec![q(&k, &[0, -1], &[1]), q(&k, &[-1], &[1])],
        }],
    )
    .unwrap();
    let y = quadratic.monomial(&k, 1);
    let slope = quadratic.derivative(&k, &y).unwrap();
    let factor = vec![q(&k, &[1], &[1]), q(&k, &[2], &[1])];
    let mut expected = quadratic.zero(&k);
    expected[0] = q(&k, &[-1], &[1]);
    assert_eq!(quadratic.multiply(&k, &factor, &slope).unwrap(), expected);
}

#[test]
fn an_equation_with_a_repeated_root_is_rejected() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // (y − x)² = 0.
    let found = Algebra::new(
        &k,
        &[Extension {
            degree: 2,
            power: vec![q(&k, &[0, 0, -1], &[1]), q(&k, &[0, 2], &[1])],
        }],
    );
    assert!(matches!(found, Err(Error::InvalidInput(_))));
}
