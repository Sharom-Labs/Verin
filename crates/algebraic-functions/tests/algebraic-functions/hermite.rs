use verin_algebraic_functions::{Element, OrdinaryDerivation, RationalField, hermite, polynomial};
use verin_arithmetic::Rational;
use verin_execution::Run;

use crate::support::{CASES, Curve, Generator, curve, p};

fn has_square_free_denominator(k: &RationalField<'_>, a: &Element<Rational>) -> bool {
    let slope = polynomial::derivative(k, a.denominator()).unwrap();
    a.denominator().is_constant()
        || polynomial::gcd(k, a.denominator(), &slope)
            .unwrap()
            .is_constant()
}

fn with_denominator(
    random: &mut Generator,
    field: &Curve<'_>,
    denominator: &[i64],
) -> Element<Rational> {
    let k = field.constants();
    field
        .element(random.coordinates(field), p(k, denominator))
        .unwrap()
}

#[test]
#[ignore = "slow: random differentials on many curves"]
fn a_reduction_adds_up_and_leaves_simple_poles() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let mut random = Generator::new(31);
    for _ in 0..CASES {
        let (field, derivatives) = curve(&k, &random.equation(&k));
        // (x + 1)³ (x − 2)².
        let f = with_denominator(&mut random, &field, &[4, 8, 1, -5, -1, 1]);
        let found = hermite::reduce(&field, &derivatives, &OrdinaryDerivation, &f).unwrap();
        let derivative = field
            .derivative(&derivatives, &OrdinaryDerivation, &found.rational)
            .unwrap();
        assert_eq!(field.add(&derivative, &found.remaining).unwrap(), f);
        assert!(has_square_free_denominator(&k, &found.remaining));
    }
}

#[test]
#[ignore = "slow: random differentials on many curves"]
fn a_derivative_with_proper_coordinates_is_reduced_to_zero() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let mut random = Generator::new(32);
    for _ in 0..CASES {
        let (field, derivatives) = curve(&k, &random.equation(&k));
        // Numerators of degree 1 over x² (x − 3).
        let g = with_denominator(&mut random, &field, &[0, 0, -3, 1]);
        let f = field
            .derivative(&derivatives, &OrdinaryDerivation, &g)
            .unwrap();
        let found = hermite::reduce(&field, &derivatives, &OrdinaryDerivation, &f).unwrap();
        assert!(found.remaining.is_zero());
        assert_eq!(found.rational, g);
    }
}
