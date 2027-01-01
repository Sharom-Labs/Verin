//! Factorization of multivariate integer polynomials.

use verin_polynomials::{
    Monomial, MonomialOrder, MultivariateIntegerFactorization, MultivariateIntegerPolynomial,
    MultivariateIrreducibilityEvidence, PolynomialError,
};

use crate::support::{CASES, Generator, expired_run, integer, product, run, sparse};

type Polynomial = MultivariateIntegerPolynomial;

fn assert_factors(input: &Polynomial) -> MultivariateIntegerFactorization {
    let factorization = input.factor(&run()).unwrap();
    assert!(factorization.check(input, &run()).unwrap());
    assert_eq!(factorization.evidence.len(), factorization.factors.len());
    for (factor, _) in &factorization.factors {
        assert!(!factor.leading_term().unwrap().1.is_negative());
    }
    factorization
}

fn factor_list(factorization: &MultivariateIntegerFactorization) -> Vec<(Polynomial, usize)> {
    factorization.factors.clone()
}

#[test]
fn difference_of_squares() {
    let _test = verin_test_support::start();
    let factorization = assert_factors(&sparse(2, "x^2 - y^2"));
    assert_eq!(factorization.content, integer(1));
    assert_eq!(
        factor_list(&factorization),
        vec![(sparse(2, "x - y"), 1), (sparse(2, "x + y"), 1)]
    );
}

#[test]
fn contents_signs_and_multiplicities() {
    let _test = verin_test_support::start();
    let input = product(&[
        &sparse(3, "-2*y - 2"),
        &sparse(3, "x + y"),
        &sparse(3, "x + y"),
        &sparse(3, "x^2 + y*z + 1"),
    ]);
    let factorization = assert_factors(&input);
    assert_eq!(factorization.content, integer(-2));
    assert_eq!(
        factor_list(&factorization),
        vec![
            (sparse(3, "y + 1"), 1),
            (sparse(3, "x + y"), 2),
            (sparse(3, "x^2 + y*z + 1"), 1),
        ]
    );
    assert!(matches!(
        factorization.evidence[2],
        MultivariateIrreducibilityEvidence::Linear { .. }
            | MultivariateIrreducibilityEvidence::Evaluation { .. }
    ));
}

#[test]
fn factors_have_positive_leading_coefficients_in_the_input_order() {
    let _test = verin_test_support::start();
    for order in [
        MonomialOrder::GradedLexicographic,
        MonomialOrder::GradedReverseLexicographic,
    ] {
        let factor = sparse(2, "y^2 - x").with_order(order);
        let input = factor.negate();
        let odd = assert_factors(&input);
        assert_eq!(odd.content, integer(-1));
        assert_eq!(odd.factors, vec![(factor.clone(), 1)]);

        let even = assert_factors(&input.multiply(&input, &run()).unwrap());
        assert_eq!(even.content, integer(1));
        assert_eq!(even.factors, vec![(factor, 2)]);
    }
}

#[test]
fn irreducible_polynomials_stay_whole() {
    let _test = verin_test_support::start();
    let input = sparse(3, "x^3 + y^3 + z^3 + x*y*z + 1");
    let factorization = assert_factors(&input);
    assert_eq!(factor_list(&factorization), vec![(input, 1)]);
    assert!(matches!(
        factorization.evidence[0],
        MultivariateIrreducibilityEvidence::Evaluation { .. }
    ));
}

#[test]
fn a_polynomial_leading_coefficient() {
    let _test = verin_test_support::start();
    let a = sparse(2, "y*x + 3");
    let b = sparse(2, "y*x^2 - 2");
    let factorization = assert_factors(&product(&[&a, &b]));
    assert_eq!(factor_list(&factorization), vec![(a, 1), (b, 1)]);
}

#[test]
fn an_interrupted_lift_keeps_an_exact_divisor_and_quotient() {
    use std::time::Duration;
    use verin_execution::{CancelToken, Clock, EngineMemory, FakeClock, Limits, Run};

    let _test = verin_test_support::start();
    let p = sparse(2, "x - y");
    let q = sparse(2, "x + y");
    let input = product(&[&p, &q]);
    let clock = FakeClock::new();
    let limit = Duration::from_secs(1);
    let bounded = Run::new(
        Limits {
            time_limit: Some(limit),
            ..Limits::default()
        },
        Clock::Fake(clock.clone()),
        CancelToken::new(),
        EngineMemory::new(),
        1,
    );
    let mut saved = None;
    let result = input.factor_observing_lifts(&bounded, Some(&mut saved), || clock.advance(limit));
    assert!(matches!(result, Err(PolynomialError::Interrupted(_))));
    let saved = saved.expect("an exact split survives the interrupted lift");
    let [layer] = &saved.layers[..] else {
        panic!("expected one square-free layer")
    };
    assert_eq!(layer.multiplicity, 1);
    let [left, right] = &layer.pending[..] else {
        panic!("expected a divisor and exact quotient")
    };
    assert_eq!(product(&[left, right]), input);
    let fresh = run();
    let mut resumed = left.factor(&fresh).unwrap().factors;
    resumed.extend(right.factor(&fresh).unwrap().factors);
    let full = input.factor(&fresh).unwrap();
    assert_eq!(resumed.len(), full.factors.len());
    assert!(resumed.iter().all(|piece| full.factors.contains(piece)));
}

#[test]
#[ignore = "slow: three factors with polynomial leading coefficients"]
fn non_monic_leading_coefficients() {
    // Leading coefficients in x that are polynomials in y and z.
    let a = sparse(3, "y*x^2 + z*x + 1");
    let b = sparse(3, "z*x^3 + x^3 - y");
    let c = sparse(3, "x*y*z + 2*x - 3");
    let input = product(&[&a, &b, &c]);
    let factorization = assert_factors(&input);
    let mut expected = vec![(c, 1), (a, 1), (b, 1)];
    expected.sort_by_key(|(p, _)| (p.total_degree(), p.terms().len()));
    assert_eq!(factor_list(&factorization), expected);
}

#[test]
fn constants_and_zero() {
    let _test = verin_test_support::start();
    let zero = Polynomial::zero(2, MonomialOrder::Lexicographic);
    let factorization = assert_factors(&zero);
    assert_eq!(factorization.content, integer(0));
    assert!(factorization.factors.is_empty());
    let seven = Polynomial::constant(2, MonomialOrder::Lexicographic, integer(-7));
    assert_eq!(assert_factors(&seven).content, integer(-7));
}

#[test]
fn univariate_factors_keep_their_evidence() {
    let _test = verin_test_support::start();
    let factorization = assert_factors(&sparse(2, "y^4 - 1"));
    assert_eq!(factorization.factors.len(), 3);
    assert!(matches!(
        factorization.evidence[2],
        MultivariateIrreducibilityEvidence::Univariate { variable: 1, .. }
    ));
}

#[test]
fn graded_order_is_kept() {
    let _test = verin_test_support::start();
    let order = MonomialOrder::GradedReverseLexicographic;
    let input = sparse(2, "x^2 - y^2").with_order(order);
    let factorization = assert_factors(&input);
    assert_eq!(factorization.factors[0].0.order(), order);
}

#[test]
fn checks_reject_wrong_records() {
    let _test = verin_test_support::start();
    let input = sparse(2, "x^2 - y^2");
    let mut factorization = input.factor(&run()).unwrap();
    factorization.factors[0].1 = 2;
    assert!(!factorization.check(&input, &run()).unwrap());
}

#[test]
fn cancellation_is_reported() {
    let _test = verin_test_support::start();
    let input = sparse(2, "x^2 - y^2");
    assert!(matches!(
        input.factor(&expired_run()),
        Err(PolynomialError::Interrupted(_))
    ));
}

#[test]
fn powers_of_a_sum_minus_one() {
    let _test = verin_test_support::start();
    // (x + y)^3 - 1 = (s - 1)(s^2 + s + 1) with s = x + y.
    let s = sparse(2, "x + y");
    let input = product(&[&s, &s, &s]).subtract(&sparse(2, "1")).unwrap();
    let factorization = assert_factors(&input);
    assert_eq!(
        factor_list(&factorization),
        vec![
            (sparse(2, "x + y - 1"), 1),
            (sparse(2, "x^2 + 2*x*y + x + y^2 + y + 1"), 1)
        ]
    );
}

#[test]
#[ignore = "slow: random bivariate products"]
fn property_products_of_irreducibles_are_recovered() {
    let mut generator = Generator::new(0xfac7);
    for _ in 0..CASES / 4 {
        let a = generator.sparse_polynomial(2, 3, 2);
        let b = generator.sparse_polynomial(2, 3, 2);
        let input = product(&[&a, &b]);
        let factorization = assert_factors(&input);
        // Every factor of a and of b divides some listed factor's power.
        for part in [&a, &b] {
            for (factor, _) in &part.factor(&run()).unwrap().factors {
                assert!(
                    factorization
                        .factors
                        .iter()
                        .any(|(listed, _)| listed == factor)
                );
            }
        }
    }
}

#[test]
#[ignore = "slow: a sweep of random trivariate products"]
fn property_sweep() {
    let mut generator = Generator::new(0x5eed);
    for _ in 0..200 {
        let a = generator.sparse_polynomial(3, 4, 3);
        let b = generator.sparse_polynomial(3, 4, 3);
        let c = generator.sparse_polynomial(3, 3, 2);
        let input = product(&[&a, &b, &c]);
        let factorization = assert_factors(&input);
        for part in [&a, &b, &c] {
            for (factor, _) in &part.factor(&run()).unwrap().factors {
                assert!(
                    factorization
                        .factors
                        .iter()
                        .any(|(listed, _)| listed == factor)
                );
            }
        }
    }
}

#[test]
fn large_coefficients_reconstruct_before_retrying_the_lift() {
    use std::time::Duration;
    use verin_execution::{CancelToken, Clock, EngineMemory, Limits, Run};

    let _test = verin_test_support::start();
    let input = sparse(
        2,
        "x^2 - y^2 + 1125899906842625*x - 1125899906842623*y + 1125899906842624",
    );
    let a = sparse(2, "x + y + 1125899906842624");
    let b = sparse(2, "x - y + 1");
    let bounded = Run::new(
        Limits {
            time_limit: Some(Duration::from_secs(1)),
            ..Limits::default()
        },
        Clock::system(),
        CancelToken::new(),
        EngineMemory::new(),
        1,
    );
    let result = input.factor(&bounded).unwrap();
    assert_eq!(result.content, integer(1));
    assert_eq!(result.factors.len(), 2);
    assert!(result.factors.contains(&(a, 1)));
    assert!(result.factors.contains(&(b, 1)));
}

/// Every main variable has a leading coefficient with several factors, so
/// they are distributed to the image factors (Wang).
#[test]
fn leading_coefficients_with_several_factors() {
    let _test = verin_test_support::start();
    let a = sparse(3, "y^2*x^2 + y + x");
    let b = sparse(3, "z^2*x^2 - z + 1");
    let factorization = assert_factors(&product(&[&a, &b]));
    let listed = factor_list(&factorization);
    assert_eq!(listed.len(), 2);
    assert!(listed.contains(&(a, 1)) && listed.contains(&(b, 1)));
}

/// Products of factors whose leading coefficients in `x` are products of
/// powers of `y`, `z`, and integers (SymPy-style sparse non-monic inputs):
/// the factorization lists exactly the factors of the parts.
#[test]
#[ignore = "slow: random trivariate products with polynomial leading coefficients"]
fn property_distributed_leading_coefficients() {
    let mut generator = Generator::new(0x1ead);
    for _ in 0..60 {
        let mut parts = Vec::new();
        for _ in 0..3 {
            let lead = generator.sparse_polynomial(3, 2, 2);
            let lead = Polynomial::new(
                3,
                MonomialOrder::Lexicographic,
                lead.terms()
                    .iter()
                    .map(|(monomial, coefficient)| {
                        let mut exponents = monomial.exponents().to_vec();
                        exponents[0] = 0;
                        (Monomial::new(exponents), coefficient.clone())
                    })
                    .collect(),
            )
            .unwrap();
            let top = product(&[&lead, &sparse(3, "x^2")]);
            parts.push(top.add(&generator.sparse_polynomial(3, 3, 1)).unwrap());
        }
        let input = product(&[&parts[0], &parts[1], &parts[2]]);
        if input.is_zero() {
            continue;
        }
        let factorization = assert_factors(&input);
        let mut expected_count = 0;
        for part in &parts {
            let part_factors = part.factor(&run()).unwrap().factors;
            for (factor, multiplicity) in &part_factors {
                expected_count += multiplicity;
                assert!(
                    factorization
                        .factors
                        .iter()
                        .any(|(listed, _)| listed == factor)
                );
            }
        }
        let count: usize = factorization.factors.iter().map(|(_, m)| m).sum();
        assert_eq!(count, expected_count);
    }
}

#[test]
#[ignore = "slow: dense polynomial in a weighted linear coordinate"]
fn weighted_linear_coordinate_preserves_content_and_multiplicities() {
    let run = run();
    for order in [
        MonomialOrder::Lexicographic,
        MonomialOrder::GradedReverseLexicographic,
    ] {
        let linear = sparse(3, "x - 2*y + 3*z").with_order(order);
        let left = linear
            .subtract(&Polynomial::constant(3, order, integer(1)))
            .unwrap();
        // Eisenstein after restriction to x, including a nonzero linear term.
        for (degree, slope) in [(13, 0), (19, -4)] {
            let right = linear
                .power(degree, &run)
                .unwrap()
                .add(
                    &linear
                        .multiply(&Polynomial::constant(3, order, integer(slope)), &run)
                        .unwrap(),
                )
                .unwrap()
                .add(&Polynomial::constant(3, order, integer(2)))
                .unwrap();
            let input = product(&[
                &Polynomial::constant(3, order, integer(-7)),
                &left,
                &left,
                &right,
            ]);
            let result = assert_factors(&input);
            assert_eq!(result.content, integer(-7));
            assert_eq!(result.factors, [(left.clone(), 2), (right, 1)]);
        }
    }
}

#[test]
#[ignore = "slow: factoring a dense product in a translated weighted coordinate"]
fn translated_weighted_coordinates_keep_exact_factors_and_multiplicities() {
    let order = MonomialOrder::Lexicographic;
    let constant = |c| Polynomial::constant(3, order, integer(c));
    // The shift by three is realizable using z but not using y alone.
    let line = sparse(3, "3 + x - 2*y + 3*z");
    let power = line.power(8, &run()).unwrap();
    // In the translated coordinates these are cyclotomic and Eisenstein,
    // respectively. Changing back preserves their irreducibility.
    let left = power.add(&constant(1)).unwrap();
    let right = power.add(&constant(2)).unwrap();
    let input = product(&[&constant(-7), &left, &left, &right]);
    let result = assert_factors(&input);
    assert_eq!(result.content, integer(-7));
    assert_eq!(result.factors, [(left, 2), (right, 1)]);
}

#[test]
#[ignore = "slow: dense nonmonic multivariate factorization"]
fn linear_leading_coefficient_that_is_a_unit_at_the_origin() {
    let a = sparse(4, "1 + y + z + w")
        .power(5, &run())
        .unwrap()
        .add(&sparse(4, "x"))
        .unwrap();
    let b = sparse(4, "2 + 2*y + 3*z + w")
        .power(5, &run())
        .unwrap()
        .add(&sparse(4, "x*y + x"))
        .unwrap();
    let input = product(&[&a, &b]);
    let got = assert_factors(&input);
    assert_eq!(factor_list(&got), vec![(a, 1), (b, 1)]);
}

#[test]
fn a_large_monomial_factors_with_a_small_working_set() {
    let _test = verin_test_support::start();
    let input = sparse(1, "-3*x^400000");
    let cap = verin_execution::process_resident_memory().map(|bytes| bytes + (4 << 20));
    let result = input.factor(&run().within_budget(None, cap)).unwrap();
    assert_eq!(result.content, integer(-3));
    assert_eq!(result.factors, vec![(sparse(1, "x"), 400000)]);
}

#[test]
fn linear_in_one_variable_does_not_require_a_dense_projection_in_another() {
    let _test = verin_test_support::start();
    for text in ["x^20000 + y", "x^20001 + x*y + y", "x^2000001 + x*y + y"] {
        let input = sparse(2, text);
        assert_eq!(assert_factors(&input).factors, vec![(input, 1)]);
    }
}

/// Sparse factors in four variables whose leading coefficients in every
/// variable vanish at zero, so the lift starts from a point with no zero
/// coordinate. The first is linear in `y`, the second a quadratic in `y`
/// without linear term whose end coefficients have no square product up to
/// sign, and the third linear in `w`, each primitive: all irreducible.
#[test]
#[ignore = "slow: lift three factors in four variables"]
fn sparse_factors_in_four_variables() {
    let factors = [
        sparse(4, "x^3*y + 5*z^2*w + y*w - 7"),
        sparse(4, "x^2*z^3 + x*y^2*w - 3*w^2 + 2"),
        sparse(4, "x^2*w + x*y*z + z^4 + 5*y^3"),
    ];
    let input = product(&[&factors[0], &factors[1], &factors[2]]);
    let factorization = assert_factors(&input);
    assert_eq!(factorization.content, integer(1));
    assert_eq!(factorization.factors.len(), 3);
    for factor in factors {
        assert!(factorization.factors.contains(&(factor, 1)));
    }
}

/// Two factors linear in one variable with coprime coefficients there, so
/// irreducible, whose leading coefficients vanish at zero.
#[test]
fn two_sparse_factors_lifted_from_a_nonzero_point() {
    let _test = verin_test_support::start();
    let factors = [sparse(3, "x^2*y + z + 3"), sparse(3, "x^2*z + y - 2")];
    let input = product(&[&factors[0], &factors[1]]);
    let factorization = assert_factors(&input);
    assert_eq!(factorization.factors.len(), 2);
    for factor in factors {
        assert!(factorization.factors.contains(&(factor, 1)));
    }
}

/// At zero the image splits as `(x - 1) (x + 1)`, and so it does wherever
/// `1 + y^2 + z^2` is a square, but as a polynomial that is not a square.
#[test]
fn an_image_can_split_where_the_polynomial_does_not() {
    let _test = verin_test_support::start();
    let input = sparse(3, "x^2 - y^2 - z^2 - 1");
    assert_eq!(assert_factors(&input).factors, vec![(input, 1)]);
}

#[test]
#[ignore = "slow: lifting random sparse factors in several variables"]
fn random_sparse_products_split_at_least_into_their_factors() {
    let mut generator = Generator::new(8801);
    for _ in 0..200 {
        let count = 3 + generator.below(2) as usize;
        let a = generator.sparse_polynomial(count, 7, 5);
        let b = generator.sparse_polynomial(count, 7, 5);
        let c = generator.sparse_polynomial(count, 4, 3);
        let input = product(&[&a, &b, &c]);
        let factorization = assert_factors(&input);
        let pieces: usize = [&a, &b, &c]
            .iter()
            .map(|factor| {
                let factorization = assert_factors(factor);
                factorization
                    .factors
                    .iter()
                    .map(|(_, multiplicity)| *multiplicity)
                    .sum::<usize>()
            })
            .sum();
        let found: usize = factorization
            .factors
            .iter()
            .map(|(_, multiplicity)| *multiplicity)
            .sum();
        assert_eq!(found, pieces);
    }
}
