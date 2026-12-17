//! Bases stored from SymPy's `test_groebnertools.py` and `test_polytools.py`
//! (SymPy 1.14, BSD licensed), with the generators renamed `x, y, z, w`.

use cedar_polynomials::{
    MonomialOrder, MultivariateIntegerPolynomial, MultivariateRationalPolynomial, PolynomialError,
};
use cedar_test_support::start;

use super::{parse, parse_all, to_rational};
use crate::support::{expired_run, modulus, run};

const LEX: MonomialOrder = MonomialOrder::Lexicographic;
const GRADED: MonomialOrder = MonomialOrder::GradedLexicographic;
const REVERSE: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

fn basis(
    order: MonomialOrder,
    count: usize,
    inputs: &[&str],
) -> Vec<MultivariateIntegerPolynomial> {
    MultivariateIntegerPolynomial::groebner_basis(&parse_all(order, count, inputs), &run()).unwrap()
}

const KATSURA_3: [&str; 3] = [
    "x + 2*y + 2*z - 1",
    "x^2 + 2*y^2 + 2*z^2 - x",
    "2*x*y + 2*y*z - y",
];

#[test]
fn katsura_3_lexicographic() {
    let _guard = start();
    assert_eq!(
        basis(LEX, 3, &KATSURA_3),
        parse_all(
            LEX,
            3,
            &[
                "7*x + 8*z + 158*z^2 - 420*z^3 - 7",
                "7*y + 3*z - 79*z^2 + 210*z^3",
                "84*z^4 - 40*z^3 + z^2 + z",
            ]
        )
    );
}

#[test]
fn katsura_3_graded_lexicographic() {
    let _guard = start();
    // SymPy lists the same elements with other signs and order.
    assert_eq!(
        basis(GRADED, 3, &KATSURA_3),
        parse_all(
            GRADED,
            3,
            &[
                "210*z^3 - 79*z^2 + 7*y + 3*z",
                "5*y^2 - 3*z^2 - y + z",
                "10*y*z + 12*z^2 - y - 4*z",
                "x + 2*y + 2*z - 1",
            ]
        )
    );
}

#[test]
fn cyclic_4_lexicographic() {
    let _guard = start();
    let inputs = [
        "x + y + z + w",
        "x*y + x*w + y*z + y*w",
        "x*y*z + x*y*w + x*z*w + y*z*w",
        "x*y*z*w - 1",
    ];
    assert_eq!(
        basis(LEX, 4, &inputs),
        parse_all(
            LEX,
            4,
            &[
                "4*x + 3*w^9 - 4*w^5 - 3*w",
                "4*y + 4*z - 3*w^9 + 4*w^5 + 7*w",
                "4*z^2 + 3*w^10 - 4*w^6 - 3*w^2",
                "4*z*w^4 + 4*z - w^9 + 4*w^5 + 5*w",
                "w^12 - w^8 - w^4 + 1",
            ]
        )
    );
}

#[test]
fn minimal_polynomial_over_the_rationals_is_monic() {
    let _guard = start();
    let inputs: Vec<MultivariateRationalPolynomial> = parse_all(
        LEX,
        3,
        &["x^3 + x + 1", "y^2 + y + 1", "x*z + y*z - x^2 - y"],
    )
    .iter()
    .map(to_rational)
    .collect();
    let result = MultivariateRationalPolynomial::groebner_basis(&inputs, &run()).unwrap();
    // SymPy: x + 155/2067 z^5 - ..., y + 4/53 z^5 - ..., z^6 - 7 z^5 + ...
    let expected_integer = parse_all(
        LEX,
        3,
        &[
            "2067*x + 155*z^5 - 1065*z^4 + 6062*z^3 - 11061*z^2 + 6878*z - 975",
            "159*y + 12*z^5 - 91*z^4 + 523*z^3 - 1161*z^2 + 1043*z - 308",
            "z^6 - 7*z^5 + 41*z^4 - 82*z^3 + 89*z^2 - 46*z + 13",
        ],
    );
    assert_eq!(result.len(), 3);
    for (actual, expected) in result.iter().zip(&expected_integer) {
        let leading = expected.terms()[0].1.clone();
        let scale =
            cedar_arithmetic::Rational::new(cedar_arithmetic::Integer::ONE, leading, &run())
                .unwrap();
        let monic = to_rational(expected)
            .multiply_by_term(&cedar_polynomials::Monomial::one(3), &scale, &run())
            .unwrap();
        assert_eq!(actual, &monic);
    }
}

#[test]
fn trivial_ideals() {
    let _guard = start();
    assert!(
        MultivariateIntegerPolynomial::groebner_basis(&[], &run())
            .unwrap()
            .is_empty()
    );
    let zero = MultivariateIntegerPolynomial::zero(2, LEX);
    assert!(
        MultivariateIntegerPolynomial::groebner_basis(&[zero], &run())
            .unwrap()
            .is_empty()
    );
    // x*y - 1 and y: 1 = y*x - (x*y - 1).
    assert_eq!(
        basis(REVERSE, 2, &["x*y - 1", "y"]),
        parse_all(REVERSE, 2, &["1"])
    );
    assert_eq!(
        basis(LEX, 2, &["-6*x^2 + 4*y"]),
        parse_all(LEX, 2, &["3*x^2 - 2*y"])
    );
}

#[test]
fn modulo_a_prime() {
    let _guard = start();
    let inputs = parse_all(LEX, 2, &["x^2 + 1", "x + 1"]);
    // Over the rationals x = -1 is no root of x^2 + 1; modulo 2 it is.
    assert_eq!(
        MultivariateIntegerPolynomial::groebner_basis(&inputs, &run()).unwrap(),
        parse_all(LEX, 2, &["1"])
    );
    assert_eq!(
        MultivariateIntegerPolynomial::groebner_basis_modulo(&inputs, modulus(2), &run()).unwrap(),
        parse_all(LEX, 2, &["x + 1"])
    );
    let inputs = parse_all(LEX, 2, &["3*x*y - 1", "y^2 - 2"]);
    assert_eq!(
        MultivariateIntegerPolynomial::groebner_basis_modulo(&inputs, modulus(7), &run()).unwrap(),
        // y^2 = 2 and 3xy = 1, so 6x = 3xy^2 = y and x = 6y = -y.
        parse_all(LEX, 2, &["x + y", "y^2 + 5"])
    );
}

#[test]
fn different_rings_and_interruption() {
    let _guard = start();
    let a = parse(LEX, 2, "x + y");
    let b = parse(REVERSE, 2, "x - y");
    assert_eq!(
        MultivariateIntegerPolynomial::groebner_basis(&[a.clone(), b], &run()),
        Err(PolynomialError::DifferentRings)
    );
    let inputs = parse_all(LEX, 3, &KATSURA_3);
    assert!(matches!(
        MultivariateIntegerPolynomial::groebner_basis(&inputs, &expired_run()),
        Err(PolynomialError::Interrupted(_))
    ));
}
