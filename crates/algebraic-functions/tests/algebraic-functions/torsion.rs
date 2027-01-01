//! Orders of divisor classes, and the reductions that find them.

use verin_algebraic_functions::torsion::{
    Construction, DivisorSum, GoodReductions, ReducibleDivisor, Torsion, order_modulo, torsion,
};
use verin_algebraic_functions::{
    FunctionField, IncompleteReason, Limits, NumberField, OrderModulo, Place, Polynomial,
    RationalField, TorsionEvidence,
};
use verin_arithmetic::Rational;
use verin_execution::Run;

use crate::support::{Curve, curve, equation, p};

type Extended<'r> = FunctionField<NumberField<'r>>;

/// The curve over ℚ as a number field, from its multiplication table.
fn extended<'r>(field: &Curve<'r>) -> Extended<'r> {
    let constants = NumberField::trivial(*field.constants());
    let size = field.degree();
    let product = |i, j| {
        field
            .multiply_coordinates(&field.basis_coordinates(i), &field.basis_coordinates(j))
            .unwrap()
            .iter()
            .map(|entry| constants.embed_polynomial(entry))
            .collect()
    };
    let products = (0..size)
        .map(|i| (0..size).map(|j| product(i, j)).collect())
        .collect();
    let degrees = field.infinity_degrees().to_vec();
    FunctionField::new(constants.clone(), products, degrees).unwrap()
}

/// The divisor `(a, b) − (a, −b)` on `z² = f(x)`, `f` monic. `b²` must be
/// `f(a)`, and not zero.
fn opposite_points(field: &Curve<'_>, a: i64, b: i64) -> DivisorSum<Polynomial<Rational>> {
    let k = field.constants();
    let extended = extended(field);
    let constants = extended.constants();
    let point = |value: i64| {
        let line = [p(k, &[-value]), p(k, &[1])]
            .iter()
            .map(|entry| constants.embed_polynomial(entry))
            .collect();
        let modulus = constants.embed_polynomial(&p(k, &[-a, 1]));
        extended.ideal_modulo(&modulus, &[line]).unwrap()
    };
    DivisorSum {
        parts: vec![(point(b), 1), (point(-b), -1)],
    }
}

fn decide(field: &Curve<'_>, a: i64, b: i64, construction: Construction) -> Torsion<Rational> {
    let divisor = opposite_points(field, a, b);
    torsion(
        field,
        &extended(field),
        &divisor,
        construction,
        &Limits::default(),
    )
    .unwrap()
}

fn at(prime: u64) -> Place {
    Place {
        prime,
        letters: Vec::new(),
    }
}

#[test]
#[ignore = "slow: orders on several reduced curves"]
fn known_orders_of_differences_of_points() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    for (constant, factor, a, b, expected) in [
        // (z − 1)/x² on z² = x⁴ + 1.
        (1, &[1, 0, 0, 0, 1][..], 0, 1, 2),
        // z² = x⁴ + x² + 1.
        (1, &[1, 0, 1, 0, 1][..], 0, 1, 2),
    ] {
        let (field, _) = curve(&k, &equation(&k, 2, constant, &[(1, factor)]));
        let mut functions = Vec::new();
        for construction in [Construction::Modular, Construction::Exact] {
            let Torsion::Principal { order, function } = decide(&field, a, b, construction) else {
                panic!("the divisor is torsion");
            };
            assert_eq!(order, expected);
            functions.push(function);
        }
        // Both ways find the same function up to a constant.
        let extended = extended(&field);
        let quotient = extended
            .multiply(&functions[0], &extended.inverse(&functions[1]).unwrap())
            .unwrap();
        assert!(quotient.denominator().is_constant());
        assert!(quotient.numerators()[0].is_constant());
        assert!(quotient.numerators()[1..].iter().all(Polynomial::is_zero));
    }
}

#[test]
#[ignore = "slow: orders on several reduced curves"]
fn a_point_of_infinite_order_is_proved_not_torsion() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // z² = x⁴ + x + 1: order 7 modulo 3, and above 7 modulo 5 (it is 9).
    let (field, _) = curve(&k, &equation(&k, 2, 1, &[(1, &[1, 1, 0, 0, 1])]));
    let Torsion::NotTorsion(evidence) = decide(&field, 0, 1, Construction::Modular) else {
        panic!("the divisor is not torsion");
    };
    assert_eq!(
        evidence,
        TorsionEvidence::DifferentOrders {
            first: OrderModulo {
                place: at(3),
                order: 7
            },
            second: at(5),
            second_order: None,
        }
    );
}

#[test]
#[ignore = "slow: orders on several reduced curves"]
fn a_limit_on_the_order_is_no_statement_about_the_class() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let (field, _) = curve(&k, &equation(&k, 2, 1, &[(1, &[1, 1, 0, 0, 1])]));
    let limits = Limits {
        torsion_order: 3,
        ..Limits::default()
    };
    let divisor = opposite_points(&field, 0, 1);
    let found = torsion(
        &field,
        &extended(&field),
        &divisor,
        Construction::Modular,
        &limits,
    )
    .unwrap();
    assert!(matches!(
        found,
        Torsion::Incomplete(IncompleteReason::TorsionOrder { place, limit: 3 }) if place == at(3)
    ));
}

#[test]
#[ignore = "slow: orders on several reduced curves"]
fn reductions_keep_the_genus_and_bound_the_order() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let (field, _) = curve(&k, &equation(&k, 2, 1, &[(1, &[1, 1, 0, 0, 1])]));
    let divisor = opposite_points(&field, 0, 1);
    let constants = NumberField::trivial(k);
    for reduced in GoodReductions::new(&field, &constants, 30).unwrap() {
        let reduced = reduced.unwrap();
        // The discriminant of x⁴ + x + 1 is 229.
        assert!(![2, 229].contains(&reduced.place.prime));
        assert_eq!(reduced.curve.genus().unwrap(), field.genus().unwrap());
        let sum = divisor.reduced(&reduced).unwrap().unwrap();
        let pair = sum.multiplied_out(&reduced.curve).unwrap();
        assert_eq!(pair.zeros.degree(), 1);
        // Hasse: at most p + 1 + 2 √p points.
        let root = (reduced.place.prime as f64).sqrt();
        let most = (reduced.place.prime as f64 + 1.0 + 2.0 * root) as usize;
        let order = order_modulo(&reduced.curve, &pair, most).unwrap();
        assert!(order.is_some());
    }
}

#[test]
fn a_prime_of_bad_reduction_is_left_out() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // x² + 5 is a square modulo 5.
    let (field, _) = curve(&k, &equation(&k, 2, 1, &[(1, &[5, 0, 1])]));
    let constants = NumberField::trivial(k);
    let primes: Vec<u64> = GoodReductions::new(&field, &constants, 13)
        .unwrap()
        .map(|reduced| reduced.unwrap().place.prime)
        .collect();
    assert_eq!(primes, vec![3, 7, 11, 13]);
    // Over ℚ(i) only the primes 1 modulo 4 have an ideal of degree 1.
    let gaussian = NumberField::new(k, &p(&k, &[1, 0, 1])).unwrap();
    let primes: Vec<u64> = GoodReductions::new(&field, &gaussian, 40)
        .unwrap()
        .map(|reduced| reduced.unwrap().place.prime)
        .collect();
    assert_eq!(primes, vec![13, 17, 29, 37]);
}
