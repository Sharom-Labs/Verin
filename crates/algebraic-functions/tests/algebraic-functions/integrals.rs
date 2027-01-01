//! Whole integrals of one root. Every elementary answer is checked by its
//! derivative in `support::integral`.

use verin_algebraic_functions::{
    AlgebraicExtension, AlgebraicIntegrand, Allowance, Budget, ElementaryIntegral, Error, Fraction,
    IncompleteReason, Integral, Limits, LogarithmTerm, Obstruction, Polynomial, RationalField,
    TorsionEvidence, integrate, polynomial, verify,
};
use verin_execution::Run;

use crate::support::{Generator, integral, over_root, p, q, rational};

#[test]
#[ignore = "slow: a whole integral of genus 1"]
fn integrals_without_logarithms() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // ∫ x²/√(x³ + 1) dx = (2/3) √(x³ + 1).
    let integrand = over_root(&k, &[0, 0, 1], &[1], &[1, 0, 0, 1]);
    let Integral::Elementary(found) = integral(k, &integrand) else {
        panic!("the integral is elementary");
    };
    assert!(found.logarithms.is_empty());
    assert_eq!(found.algebraic, vec![Fraction::zero(&k), q(&k, &[2], &[3])]);
}

/// `∫ dx/√x = 2 √x`.
#[test]
fn a_root_has_a_root_as_its_integral() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let found = integral(k, &over_root(&k, &[1], &[1], &[0, 1]));
    let Integral::Elementary(found) = found else {
        panic!("the integral is elementary");
    };
    assert!(found.logarithms.is_empty());
    assert_eq!(found.algebraic, vec![Fraction::zero(&k), q(&k, &[2], &[1])]);
}

/// `∫ dx/(x √(x + 1)) = log((x + 2 − 2 √(x + 1))/x)`, and a wrong argument.
#[test]
#[ignore = "slow: two derivatives"]
fn a_logarithm_is_checked_by_its_derivative() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let integrand = over_root(&k, &[1], &[0, 1], &[1, 1]);
    let constants = AlgebraicExtension::trivial(k);
    let with_argument = |constant: &[i64]| ElementaryIntegral {
        constants: constants.clone(),
        algebraic: vec![Fraction::zero(&k); 2],
        rational: Fraction::zero(&k),
        logarithms: vec![LogarithmTerm {
            coefficient: Polynomial::one(&k),
            argument: [q(&k, constant, &[0, 1]), q(&k, &[-2], &[0, 1])]
                .iter()
                .map(|c| constants.embed_fraction(c).unwrap())
                .collect(),
            order: 1,
        }],
    };
    assert!(verify(&k, &integrand, &with_argument(&[2, 1])).unwrap());
    assert!(!verify(&k, &integrand, &with_argument(&[3, 1])).unwrap());
}

#[test]
#[ignore = "slow: reduces at several primes"]
fn a_differential_of_the_second_kind() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let found = integral(k, &over_root(&k, &[0, 1], &[1], &[1, 0, 0, 1]));
    assert!(matches!(
        found,
        Integral::NotElementary(Obstruction::SecondKind)
    ));
}

/// Without primes for the second proof the first one is not used, and an
/// allowance that is used up is no statement either.
#[test]
fn limits_end_in_no_statement() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let integrand = over_root(&k, &[1], &[1], &[1, 0, 0, 1]);
    let limits = Limits {
        confirmation_prime: 0,
        ..Limits::default()
    };
    assert!(matches!(
        integrate(&k, &integrand, &limits).unwrap(),
        Integral::Incomplete(IncompleteReason::Confirmation { limit: 0 })
    ));
    let allowance = Allowance::new(50);
    let little = RationalField::within(Budget {
        run: &run,
        allowance: Some(&allowance),
    });
    let stopped = integrate(&little, &integrand, &Limits::default());
    assert!(matches!(stopped, Err(Error::WorkLimit)));
}

#[test]
#[ignore = "slow: whole integrals"]
fn integrals_on_rational_curves() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    for (numerator, denominator, f) in [
        (&[1_i64][..], &[1_i64][..], &[1_i64, 0, 1][..]),
        (&[1][..], &[1][..], &[1, 0, -1][..]),
        (&[1][..], &[1, 1][..], &[0, 1][..]),
        (&[1, 0, 1][..], &[1][..], &[1, 0, 1][..]),
        (&[1][..], &[-1, 1][..], &[3, 2, 1][..]),
    ] {
        let found = integral(k, &over_root(&k, numerator, denominator, f));
        let Integral::Elementary(found) = found else {
            panic!("the integral is elementary");
        };
        assert!(found.logarithms.iter().all(|term| term.order == 1));
    }
}

#[test]
#[ignore = "slow: whole integrals"]
fn the_field_of_the_residues_is_imaginary_for_an_inverse_sine() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let Integral::Elementary(found) = integral(k, &over_root(&k, &[1], &[1], &[1, 0, -1])) else {
        panic!("the integral is elementary");
    };
    assert_eq!(found.constants.modulus(), &p(&k, &[1, 0, 1]));
    assert_eq!(found.logarithms.len(), 1);
}

#[test]
#[ignore = "slow: whole integrals"]
fn a_logarithm_with_a_third() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // ∫ dx/(x √(x³ + 1)): the two points over 0 differ by a class of order
    // 3.
    let Integral::Elementary(found) = integral(k, &over_root(&k, &[1], &[0, 1], &[1, 0, 0, 1]))
    else {
        panic!("the integral is elementary");
    };
    assert_eq!(found.logarithms.len(), 1);
    assert_eq!(found.logarithms[0].order, 3);
    assert_eq!(
        found.logarithms[0].coefficient.coefficient(&k, 0).abs(),
        rational(1, 3, &k)
    );
}

#[test]
#[ignore = "slow: a function of degree 8"]
fn a_logarithm_with_an_eighth() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // ∫ x dx/√(x⁴ + 10 x² − 96 x − 71) (Chebyshev; Davenport 1981).
    let Integral::Elementary(found) =
        integral(k, &over_root(&k, &[0, 1], &[1], &[-71, -96, 10, 0, 1]))
    else {
        panic!("the integral is elementary");
    };
    assert_eq!(found.logarithms.len(), 1);
    assert_eq!(found.logarithms[0].order, 8);
}

#[test]
#[ignore = "slow: whole integrals"]
fn the_same_integrand_with_another_constant_is_not_elementary() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // 72 in place of 71: orders 3 modulo 7 and 13 modulo 11.
    let found = integral(k, &over_root(&k, &[0, 1], &[1], &[-72, -96, 10, 0, 1]));
    let Integral::NotElementary(Obstruction::NotTorsion(TorsionEvidence::DifferentOrders {
        first,
        second,
        second_order,
    })) = found
    else {
        panic!("the divisor is not torsion");
    };
    assert_eq!((first.place.prime, first.order), (7, 3));
    assert_eq!((second.prime, second_order), (11, None));
}

#[test]
#[ignore = "slow: whole integrals"]
fn a_logarithm_on_a_curve_of_genus_two() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // (3 x⁵ + 2)/(√(x⁵ − 1) (x⁵ − x² − 1)) is the derivative of
    // log ((√(x⁵ − 1) − x)/(√(x⁵ − 1) + x)).
    let integrand = over_root(
        &k,
        &[2, 0, 0, 0, 0, 3],
        &[-1, 0, -1, 0, 0, 1],
        &[-1, 0, 0, 0, 0, 1],
    );
    let Integral::Elementary(found) = integral(k, &integrand) else {
        panic!("the integral is elementary");
    };
    assert_eq!(found.logarithms.len(), 1);
    assert_eq!(found.logarithms[0].order, 1);
}

#[test]
#[ignore = "slow: whole integrals"]
fn differentials_of_the_first_and_second_kind() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let cubic = [1, 0, 0, 1];
    let first = integral(k, &over_root(&k, &[1], &[1], &cubic));
    assert!(matches!(
        first,
        Integral::NotElementary(Obstruction::FirstKind)
    ));
    let second = integral(k, &over_root(&k, &[0, 1], &[1], &cubic));
    assert!(matches!(
        second,
        Integral::NotElementary(Obstruction::SecondKind)
    ));
}

#[test]
#[ignore = "slow: whole integrals"]
fn a_cube_root_and_a_fourth_root() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // (x³ − x)^(−1/3) = y²/(x³ − x) and 1/((x − 1) x^(1/3)) = y²/(x (x − 1)).
    for (radicand, below) in [
        (&[0_i64, -1, 0, 1][..], &[0_i64, -1, 0, 1][..]),
        (&[0, 1][..], &[0, -1, 1][..]),
    ] {
        let zero = Fraction::zero(&k);
        let integrand = AlgebraicIntegrand::with_root(
            &k,
            3,
            q(&k, radicand, &[1]),
            vec![zero.clone(), zero, q(&k, &[1], below)],
        )
        .unwrap();
        assert!(matches!(integral(k, &integrand), Integral::Elementary(_)));
    }
}

#[test]
#[ignore = "slow: whole integrals"]
fn a_radicand_with_a_denominator_and_multiple_factors() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // √((x + 1)³/(x − 1)).
    let integrand = AlgebraicIntegrand::with_root(
        &k,
        2,
        q(&k, &[1, 3, 3, 1], &[-1, 1]),
        vec![q(&k, &[1], &[0, 1]), q(&k, &[1], &[1])],
    )
    .unwrap();
    let Integral::Elementary(found) = integral(k, &integrand) else {
        panic!("the integral is elementary");
    };
    // The term without a root is handed back.
    assert_eq!(found.rational, q(&k, &[1], &[0, 1]));
}

#[test]
#[ignore = "slow: whole integrals"]
fn a_changed_answer_fails_the_check() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let integrand = over_root(&k, &[1], &[0, 1], &[1, 0, 0, 1]);
    let Integral::Elementary(mut found) = integral(k, &integrand) else {
        panic!("the integral is elementary");
    };
    let coefficient = &mut found.logarithms[0].coefficient;
    *coefficient = polynomial::scale(&k, coefficient, &rational(2, 1, &k)).unwrap();
    assert!(!verify(&k, &integrand, &found).unwrap());
    found.logarithms.clear();
    assert!(!verify(&k, &integrand, &found).unwrap());
}

#[test]
fn what_is_not_decided_has_a_reason() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // y² = 4 x²: two lines.
    let integrand = over_root(&k, &[1], &[1], &[0, 0, 4]);
    assert!(matches!(
        integral(k, &integrand),
        Integral::Incomplete(IncompleteReason::CurveNotIrreducible { components: 2 })
    ));
    let integrand = over_root(&k, &[1], &[1], &[1, 0, -1]);
    let limits = Limits {
        residue_field_degree: 1,
        ..Limits::default()
    };
    assert!(matches!(
        integrate(&k, &integrand, &limits).unwrap(),
        Integral::Incomplete(IncompleteReason::ResidueFieldDegree {
            needed: 2,
            limit: 1
        })
    ));
}

#[test]
#[ignore = "slow: whole integrals"]
fn derivatives_of_random_algebraic_functions_are_integrated() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let mut random = Generator::new(61);
    for _ in 0..6 {
        let radicand = random.nonzero_polynomial(&k, 3);
        let found = AlgebraicIntegrand::with_root(
            &k,
            2,
            Fraction::from_polynomial(&k, radicand),
            vec![Fraction::zero(&k); 2],
        )
        .unwrap();
        let algebra = verin_algebraic_functions::Algebra::new(&k, &found.extensions).unwrap();
        let mut g = algebra.zero(&k);
        g[1] = Fraction::new(
            &k,
            random.nonzero_polynomial(&k, 1),
            random.nonzero_polynomial(&k, 2),
        )
        .unwrap();
        let integrand = AlgebraicIntegrand {
            coefficients: algebra.derivative(&k, &g).unwrap(),
            ..found
        };
        // A radicand that is a constant times a square is not decided.
        assert!(!matches!(
            integral(k, &integrand),
            Integral::NotElementary(_)
        ));
    }
}

/// `u′/u + v′` for random `u = a + b y` and `v = c y` on curves of genus 1 and
/// 2. An integral exists by construction, so "not elementary" is never right.
#[test]
#[ignore = "slow: whole integrals"]
fn derivatives_of_random_logarithms_are_never_called_not_elementary() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let mut random = Generator::new(17);
    for degree in [3, 4, 5, 6, 3, 4] {
        let radicand = loop {
            let found = random.nonzero_polynomial(&k, degree);
            let slope = polynomial::derivative(&k, &found).unwrap();
            if found.degree() == Some(degree)
                && polynomial::gcd(&k, &found, &slope).unwrap().is_constant()
            {
                break found;
            }
        };
        let whole = |p| Fraction::from_polynomial(&k, p);
        let found =
            AlgebraicIntegrand::with_root(&k, 2, whole(radicand), vec![Fraction::zero(&k); 2])
                .unwrap();
        let algebra = verin_algebraic_functions::Algebra::new(&k, &found.extensions).unwrap();
        let u = vec![
            whole(random.nonzero_polynomial(&k, 1)),
            whole(random.nonzero_polynomial(&k, 0)),
        ];
        let v = vec![Fraction::zero(&k), whole(random.nonzero_polynomial(&k, 1))];
        // The radicand is square-free, so u is not zero or a zero divisor.
        let inverse = algebra.inverse(&k, &u).unwrap().unwrap();
        let slope = algebra.derivative(&k, &u).unwrap();
        let logarithmic = algebra.multiply(&k, &slope, &inverse).unwrap();
        let of_algebraic = algebra.derivative(&k, &v).unwrap();
        let coefficients = logarithmic
            .iter()
            .zip(&of_algebraic)
            .map(|(a, b)| a.add(b, &k).unwrap())
            .collect();
        let integrand = AlgebraicIntegrand {
            coefficients,
            ..found
        };
        assert!(!matches!(
            integral(k, &integrand),
            Integral::NotElementary(_)
        ));
    }
}
