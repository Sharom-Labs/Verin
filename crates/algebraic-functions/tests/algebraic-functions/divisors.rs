use verin_algebraic_functions::{Ideal, RationalField};
use verin_arithmetic::Rational;
use verin_execution::Run;

use crate::support::{CASES, Curve, Generator, curve, equation, p};

/// A random nonzero ideal of the curve's ring.
fn ideal(random: &mut Generator, field: &Curve<'_>) -> Ideal<Rational> {
    let modulus = random.nonzero_polynomial(field.constants(), 2);
    let generator = random.coordinates(field);
    field.ideal_modulo(&modulus, &[generator]).unwrap()
}

#[test]
fn ideals_form_a_group_and_degrees_add() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let mut random = Generator::new(21);
    for _ in 0..CASES {
        let (field, _) = curve(&k, &random.equation(&k));
        let a = ideal(&mut random, &field);
        let b = ideal(&mut random, &field);
        let inverse = field.invert_ideal(&a).unwrap();
        assert_eq!(
            field.multiply_ideals(&a, &inverse).unwrap(),
            field.unit_ideal()
        );
        assert_eq!(inverse.degree(), -a.degree());
        let product = field.multiply_ideals(&a, &b).unwrap();
        assert_eq!(product, field.multiply_ideals(&b, &a).unwrap());
        assert_eq!(product.degree(), a.degree() + b.degree());
        let square = field.multiply_ideals(&a, &a).unwrap();
        assert_eq!(field.power_of_ideal(&a, 2).unwrap(), square);
    }
}

#[test]
fn a_principal_divisor_has_degree_zero() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let mut random = Generator::new(22);
    for _ in 0..CASES {
        let (field, _) = curve(&k, &random.equation(&k));
        let a = random.coordinates(&field);
        let b = random.coordinates(&field);
        let of_a = field.principal_ideal(&a).unwrap();
        let of_b = field.principal_ideal(&b).unwrap();
        let of_product = field
            .principal_ideal(&field.multiply_coordinates(&a, &b).unwrap())
            .unwrap();
        assert_eq!(field.multiply_ideals(&of_a, &of_b).unwrap(), of_product);
    }
}

#[test]
fn a_function_has_as_many_zeros_as_poles() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let mut random = Generator::new(24);
    for _ in 0..CASES {
        let (field, _) = curve(&k, &random.equation(&k));
        // A function u of the ideal I has at least deg I zeros, and at most
        // n deg(u) poles, all at infinity.
        let zeros = ideal(&mut random, &field);
        for u in field.reduced_basis(&zeros).unwrap() {
            assert!(zeros.degree() <= u.degree_at_infinity * field.degree() as i64);
        }
    }
}

#[test]
fn riemann_roch_holds() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let mut random = Generator::new(23);
    for _ in 0..CASES {
        let (field, _) = curve(&k, &random.equation(&k));
        let genus = field.genus().unwrap() as i64;
        let zeros = ideal(&mut random, &field);
        for order in 0..5 {
            // Poles of order `order` at infinity, zeros at `zeros`.
            let degree = order * field.degree() as i64 - zeros.degree();
            let dimension = field.dimension(&zeros, order).unwrap();
            assert!(dimension > degree - genus);
            if degree > 2 * genus - 2 {
                assert_eq!(dimension, degree + 1 - genus);
            }
            if degree < 0 {
                assert_eq!(dimension, 0);
            }
        }
    }
}

#[test]
fn a_point_on_an_elliptic_curve_is_not_principal() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // z² = x⁴ + x + 1, the points (0, 1) and (0, −1).
    let (field, _) = curve(&k, &equation(&k, 2, 1, &[(1, &[1, 1, 0, 0, 1])]));
    let point = |sign| {
        let line = vec![p(&k, &[sign]), p(&k, &[1])];
        field.ideal_modulo(&p(&k, &[0, 1]), &[line]).unwrap()
    };
    let (above, below) = (point(-1), point(1));
    assert_eq!((above.degree(), below.degree()), (1, 1));
    let both = field.multiply_ideals(&above, &below).unwrap();
    assert_eq!(both, field.ideal_modulo(&p(&k, &[0, 1]), &[]).unwrap());
    let difference = field
        .multiply_ideals(&above, &field.invert_ideal(&below).unwrap())
        .unwrap();
    assert_eq!(difference.degree(), 0);
    assert!(
        field
            .function_regular_at_infinity(&difference)
            .unwrap()
            .is_none()
    );
}
