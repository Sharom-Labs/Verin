use verin_algebraic_functions::{Element, Error, OrdinaryDerivation, Polynomial, RationalField};
use verin_arithmetic::Rational;
use verin_execution::Run;

use crate::support::{CASES, Generator, curve, equation, p};

#[test]
#[ignore = "slow: random functions on many curves"]
fn multiplication_on_a_curve_is_associative() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let mut random = Generator::new(11);
    for _ in 0..CASES {
        let (field, _) = curve(&k, &random.equation(&k));
        let a = random.element(&field);
        let b = random.element(&field);
        let c = random.element(&field);
        let left = field
            .multiply(&field.multiply(&a, &b).unwrap(), &c)
            .unwrap();
        let right = field
            .multiply(&a, &field.multiply(&b, &c).unwrap())
            .unwrap();
        assert_eq!(left, right);
    }
}

#[test]
#[ignore = "slow: random functions on many curves"]
fn nonzero_elements_have_inverses() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let mut random = Generator::new(12);
    for _ in 0..CASES {
        let (field, _) = curve(&k, &random.equation(&k));
        let one = field
            .element(field.basis_coordinates(0), Polynomial::one(&k))
            .unwrap();
        let a = random.element(&field);
        let product = field.multiply(&a, &field.inverse(&a).unwrap()).unwrap();
        assert_eq!(product, one);
        let zero = field.subtract(&a, &a).unwrap();
        assert!(zero.is_zero());
        assert_eq!(field.inverse(&zero), Err(Error::NotInvertible));
    }
}

#[test]
fn the_basis_gives_the_known_genus() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    for (degree, factors, genus) in [
        // y² = a square-free polynomial of degree 2 g + 2.
        (2, vec![(1, &[1_i64, 0, 1][..])], 0),
        (2, vec![(1, &[1, 1, 0, 0, 1][..])], 1),
        (2, vec![(1, &[1, 1, 0, 0, 0, 0, 1][..])], 2),
        // Fermat's cubic and quartic.
        (3, vec![(1, &[1, 0, 0, 1][..])], 1),
        (4, vec![(1, &[1, 0, 0, 0, 1][..])], 3),
        // y³ = x² (x + 1) is rational.
        (3, vec![(2, &[0, 1][..]), (1, &[1, 1][..])], 0),
    ] {
        let (field, _) = curve(&k, &equation(&k, degree, 1, &factors));
        assert_eq!(field.constant_field_degree(), 1);
        assert_eq!(field.genus().unwrap(), genus);
    }
}

#[test]
#[ignore = "slow: random functions on many curves"]
fn the_discriminant_has_the_degree_of_the_ramification() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let mut random = Generator::new(13);
    for _ in 0..CASES {
        let (field, _) = curve(&k, &random.equation(&k));
        // Riemann–Hurwitz without ramification at infinity.
        let expected = 2 * (field.genus().unwrap() + field.degree() - 1);
        assert_eq!(field.discriminant().unwrap().degree(), Some(expected));
    }
}

#[test]
fn a_reducible_equation_is_rejected() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // z⁴ = (x² + 1)².
    let found = equation(&k, 4, 1, &[(2, &[1, 0, 1])]).function_field(&k, &OrdinaryDerivation);
    assert!(matches!(found, Err(Error::InvalidInput(_))));
}

#[test]
#[ignore = "slow: random functions on many curves"]
fn the_derivative_satisfies_the_product_rule() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let mut random = Generator::new(14);
    for _ in 0..CASES {
        let (field, derivatives) = curve(&k, &random.equation(&k));
        let a = random.element(&field);
        let b = random.element(&field);
        let derive = |u: &Element<Rational>| {
            field
                .derivative(&derivatives, &OrdinaryDerivation, u)
                .unwrap()
        };
        let whole = derive(&field.multiply(&a, &b).unwrap());
        let parts = field
            .add(
                &field.multiply(&derive(&a), &b).unwrap(),
                &field.multiply(&a, &derive(&b)).unwrap(),
            )
            .unwrap();
        assert_eq!(whole, parts);
    }
}

#[test]
fn the_logarithmic_derivative_of_a_root() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // z² = x² + 1: z′/z = x/(x² + 1).
    let (field, derivatives) = curve(&k, &equation(&k, 2, 1, &[(1, &[1, 0, 1])]));
    let z = field
        .element(field.basis_coordinates(1), Polynomial::one(&k))
        .unwrap();
    let found = field
        .logarithmic_derivative(&derivatives, &OrdinaryDerivation, &z)
        .unwrap();
    let expected = field
        .element(
            field.polynomial_coordinates(&p(&k, &[0, 1])),
            p(&k, &[1, 0, 1]),
        )
        .unwrap();
    assert_eq!(found, expected);
}
