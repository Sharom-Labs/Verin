//! Elliptic integrals in Legendre's normal forms. Every form is checked by
//! differentiation before it is returned. Here are the constants, the cases
//! of the roots, and what is refused.

use verin_algebraic_functions::legendre::{
    Kind, LegendreForm, Number, Refusal, even_forms, legendre_form,
};
use verin_algebraic_functions::{Field, Fraction, Polynomial, RationalField};
use verin_execution::Run;

use crate::support::{p, q, rational};

fn form<'r>(
    k: &RationalField<'r>,
    numerator: &[i64],
    denominator: &[i64],
    radicand: &[i64],
) -> LegendreForm<'r> {
    let integrand = q(k, numerator, denominator);
    match legendre_form(k, &integrand, &p(k, radicand)).unwrap() {
        Ok(found) => found,
        Err(refusal) => panic!("{radicand:?}: {refusal:?}"),
    }
}

/// Whether `Σ coefficients[i] aⁱ = 0`.
fn is_root(form: &LegendreForm<'_>, coefficients: &[i64], a: &Number) -> bool {
    let field = form.numbers.field();
    let mut sum = field.zero();
    for &c in coefficients.iter().rev() {
        let product = field.multiply(&sum, a).unwrap();
        sum = field.add(&product, &field.integer(c).unwrap()).unwrap();
    }
    field.is_zero(&sum)
}

#[test]
#[ignore = "slow: reduce whole elliptic integrals"]
fn the_first_kind_with_known_parameters() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // The radicand, the pieces, and a polynomial with the root m.
    let cases: [(&[i64], usize, &[i64]); 6] = [
        // 1 − x⁴: F(arcsin(x √(2/(1 + x²))) | 1/2)/√2.
        (&[1, 0, 0, 0, -1], 1, &[-1, 2]),
        (&[-1, 0, 0, 0, 1], 1, &[-1, 2]),
        // (2 ± √3)/4.
        (&[1, 0, 0, 1], 1, &[1, -16, 16]),
        // 12 √2 − 16.
        (&[1, 0, 0, 0, 1], 1, &[-32, 32, 1]),
        // 17 − 12 √2.
        (&[0, -1, 0, 1], 2, &[1, -34, 1]),
        // (1 − x²)(4 − x²).
        (&[4, 0, -5, 0, 1], 2, &[-1, 4]),
    ];
    for (radicand, pieces, parameter) in cases {
        let found = form(&k, &[1], &[1], radicand);
        let field = found.numbers.field();
        assert_eq!(found.pieces.len(), pieces, "{radicand:?}");
        for piece in &found.pieces {
            assert!(is_root(&found, parameter, &piece.parameter), "{radicand:?}");
            // The sign is the orientation of the coordinate.
            assert_eq!(
                field.multiply(&piece.first, &piece.first).unwrap(),
                field.one()
            );
            assert!(field.is_zero(&piece.second));
            assert!(piece.third.is_empty() && piece.elementary.is_empty());
            assert!(piece.exact.is_zero());
        }
    }
}

#[test]
#[ignore = "slow: reduce whole elliptic integrals"]
fn signs_of_numbers_with_square_roots() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // m = 17 − 12 √2 is about 0.02944, and 1/m about 33.97.
    let found = form(&k, &[1], &[1], &[0, -1, 0, 1]);
    let field = found.numbers.field();
    let m = &found.pieces[0].parameter;
    for (multiple, expected) in [(33, -1), (34, 1), (35, 1)] {
        // multiple · m − 1
        let product = field
            .multiply(&field.integer(multiple).unwrap(), m)
            .unwrap();
        let difference = field.subtract(&product, &field.one()).unwrap();
        assert_eq!(found.numbers.sign(&difference).unwrap(), expected);
    }
    assert_eq!(found.numbers.sign(&field.zero()).unwrap(), 0);
}

#[test]
#[ignore = "slow: reduce whole elliptic integrals"]
fn all_three_kinds_in_all_cases_of_the_roots() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let radicands: [&[i64]; 8] = [
        // Four real branch points, with one at infinity in the first two.
        &[0, -1, 0, 1],
        &[0, 2, -1, -1],
        &[4, 0, -5, 0, 1],
        &[-4, 0, 5, 0, -1],
        // Two.
        &[1, 0, 0, 0, -1],
        &[1, 0, 0, 1],
        // None.
        &[1, 0, 0, 0, 1],
        &[2, 0, 3, 0, 1],
    ];
    for radicand in radicands {
        for (numerator, denominator) in [
            (&[0, 0, 1][..], &[1][..]),
            (&[1, 1, 0, 0, 0, 1], &[1]),
            // Simple and multiple poles, inside and outside the intervals.
            (&[1], &[-1, 2]),
            (&[1], &[-3, 1]),
            (&[2, 1], &[9, 6, 1]),
            (&[1, 0, 1], &[0, 1, 2]),
        ] {
            // Returned only when the derivative is right.
            form(&k, numerator, denominator, radicand);
        }
    }
}

#[test]
#[ignore = "slow: reduce whole elliptic integrals"]
fn a_pole_inside_the_interval_keeps_the_characteristic_below_1() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // 1/((2x − 1) √(1 − x⁴)) has a pole at 1/2.
    let found = form(&k, &[1], &[-1, 2], &[1, 0, 0, 0, -1]);
    let field = found.numbers.field();
    let [piece] = found.pieces.as_slice() else {
        panic!("there is one interval");
    };
    let [(characteristic, _)] = piece.third.as_slice() else {
        panic!("there is one pole");
    };
    let below = field.subtract(&field.one(), characteristic).unwrap();
    assert_eq!(found.numbers.sign(&below).unwrap(), 1);
    assert!(
        piece
            .elementary
            .iter()
            .all(|term| term.kind == Kind::Logarithm)
    );
    // Two from the third kind, and one from the odd part.
    assert_eq!(piece.elementary.len(), 3);
}

#[test]
#[ignore = "slow: reduce whole elliptic integrals"]
fn an_integrand_that_is_odd_gives_only_elementary_terms() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // x/√(1 − x⁴) = (arcsin(x²)/2)′
    let found = form(&k, &[0, 1], &[1], &[1, 0, 0, 0, -1]);
    let field = found.numbers.field();
    for piece in &found.pieces {
        assert!(field.is_zero(&piece.first) && field.is_zero(&piece.second));
        assert!(piece.third.is_empty());
        assert_eq!(piece.elementary.len(), 1);
        assert_eq!(piece.elementary[0].kind, Kind::Arctangent);
    }
}

#[test]
fn a_radicand_without_an_elliptic_curve_is_refused() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let found = legendre_form(&k, &q(&k, &[1], &[1]), &p(&k, &[1, 0, 1])).unwrap();
    assert!(matches!(found, Err(Refusal::Radicand)));
}

#[test]
#[ignore = "slow: factor over number fields"]
fn what_is_refused() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let one = q(&k, &[1], &[1]);
    for radicand in [&[1, 0, 1][..], &[0, 0, 1, 1], &[1, 0, 0, 0, 0, 1]] {
        let found = legendre_form(&k, &one, &p(&k, radicand)).unwrap();
        assert!(matches!(found, Err(Refusal::Radicand)), "{radicand:?}");
    }
    let found = legendre_form(&k, &one, &p(&k, &[-1, 0, 0, 0, -1])).unwrap();
    assert!(matches!(found, Err(Refusal::NowherePositive)));
    // The fixed points of x³ + 1 are −1 ± √3, and √2 is not in ℚ(√3).
    let found = legendre_form(&k, &q(&k, &[1], &[-2, 0, 1]), &p(&k, &[1, 0, 0, 1])).unwrap();
    let Err(Refusal::Poles(factor)) = found else {
        panic!("the poles are not in the field");
    };
    assert_eq!(factor, p(&k, &[-2, 0, 1]));
}

#[test]
#[ignore = "slow: reduce whole elliptic integrals"]
fn the_check_finds_a_wrong_form() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let radicand = p(&k, &[1, 0, 0, 0, -1]);
    let integrand = q(&k, &[1, 1, 1], &[-1, 2]);
    let found = form(&k, &[1, 1, 1], &[-1, 2], &[1, 0, 0, 0, -1]);
    assert!(found.verify(&integrand, &radicand).unwrap());
    let field = found.numbers.field();
    let negated = |a: &Number| field.negate(a).unwrap();
    let changes: [&dyn Fn(&mut LegendreForm<'_>); 5] = [
        &|form| form.pieces[0].first = field.zero(),
        &|form| form.pieces[0].coordinate.orientation = -1,
        &|form| form.pieces[0].parameter = field.zero(),
        &|form| form.pieces[0].elementary[0].coefficient = field.zero(),
        &|form| form.pieces[0].third[0].0 = negated(&form.pieces[0].third[0].0),
    ];
    for (i, change) in changes.iter().enumerate() {
        let mut wrong = found.clone();
        change(&mut wrong);
        assert!(!wrong.verify(&integrand, &radicand).unwrap(), "change {i}");
    }
    let other: Fraction<_> = Fraction::from_polynomial(&k, Polynomial::one(&k));
    assert!(!found.verify(&other, &radicand).unwrap());
}

#[test]
#[ignore = "slow: reduce whole elliptic integrals"]
fn a_curve_of_genus_two_with_another_involution_gives_two_forms() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // (1 + x)/√(x⁶ + 2x² + 1), and the same moved by 1.
    let forms = |integrand: &[i64], radicand: &[i64]| {
        even_forms(&k, &q(&k, integrand, &[1]), &p(&k, radicand)).unwrap()
    };
    for (integrand, radicand, center) in [
        (&[1, 1][..], &[1, 0, 2, 0, 0, 0, 1][..], 0),
        (&[0, 1], &[4, -10, 17, -20, 15, -6, 1], 1),
    ] {
        let Ok(found) = forms(integrand, radicand) else {
            panic!("the radicand is symmetric");
        };
        assert_eq!(found.center, rational(center, 1, &k));
        assert_eq!(found.radicand, p(&k, &[1, 2, 0, 1]));
        assert!(found.even.is_some() && found.odd.is_some());
        assert_eq!(found.intervals.len(), 1);
    }
    // (t − 1)(t − 4)(t − 9) is positive for 1 < t < 4 and for t > 9.
    let Ok(found) = forms(&[1], &[-36, 0, 49, 0, -14, 0, 1]) else {
        panic!("the radicand is symmetric");
    };
    assert!(found.odd.is_none());
    let pieces: Vec<_> = found.intervals.iter().map(|found| found.even).collect();
    assert_eq!(pieces.len(), 2);
    assert!(pieces[0].is_some() && pieces[1].is_some() && pieces[0] != pieces[1]);
    // No symmetry.
    assert!(matches!(
        forms(&[1], &[1, 1, 0, 0, 0, 0, 1]),
        Err(Refusal::Radicand)
    ));
}
