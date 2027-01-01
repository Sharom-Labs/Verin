use crate::support::{Generator, integer, polynomial, run};
use verin_polynomials::IntegerPolynomial;

fn seeded_products(cases: usize, max_degree: u64, max_factors: u64) {
    let run = run();
    let mut generator = Generator::new(0xd1ce_cafe);
    for _ in 0..cases {
        let content = integer(-1 - generator.below(31) as i64);
        let mut input = IntegerPolynomial::constant(content.clone());
        let mut expected: Vec<(IntegerPolynomial, usize)> = Vec::new();
        for _ in 0..2 + generator.below(max_factors - 1) {
            // Eisenstein at 2 with odd leading coefficient. The constant
            // is ±2, so these are primitive, including nonmonic inputs.
            let degree = 1 + generator.below(max_degree) as usize;
            let mut coefficients = vec![if generator.coin() { 2 } else { -2 }];
            for _ in 1..degree {
                coefficients.push(2 * generator.below(17) as i64 - 16);
            }
            coefficients.push(1 + 2 * generator.below(6) as i64);
            let factor = polynomial(&coefficients);
            let multiplicity = 1 + generator.below(3) as usize;
            input = input
                .multiply(&factor.power(multiplicity as u32, &run).unwrap(), &run)
                .unwrap();
            if let Some((_, count)) = expected.iter_mut().find(|(p, _)| p == &factor) {
                *count += multiplicity;
            } else {
                expected.push((factor, multiplicity));
            }
        }
        expected.sort_by(|(a, _), (b, _)| {
            (a.degree(), a.coefficients()).cmp(&(b.degree(), b.coefficients()))
        });
        let result = input.factor(&run).unwrap();
        assert_eq!(result.content, content);
        assert_eq!(result.factors, expected);
        assert_eq!(result.evidence.len(), expected.len());
        assert!(result.check(&input, &run).unwrap());
        assert_eq!(result, input.factor(&run).unwrap());
    }
}

#[test]
fn small_seeded_product() {
    let _test = verin_test_support::start();
    seeded_products(1, 2, 2);
}

#[test]
#[ignore = "slow: seeded nonmonic Eisenstein products with repeated factors"]
fn seeded_sweep() {
    seeded_products(100, 5, 5);
}

#[test]
#[ignore = "slow: lift through multiple machine words"]
fn large_nonmonic_leading_coefficients() {
    let run = run();
    let big = integer(2).power(150, &run).unwrap();
    let left = IntegerPolynomial::new(vec![integer(-1), big.clone()]);
    let right = IntegerPolynomial::new(vec![big, integer(3)]);
    let input = left.multiply(&right, &run).unwrap();
    let result = input.factor(&run).unwrap();
    assert_eq!(result.factors, vec![(left, 1), (right, 1)]);
    assert!(result.check(&input, &run).unwrap());
}

#[test]
#[ignore = "slow: dense nonmonic factors with wide coefficients"]
fn dense_eisenstein_product_with_wide_coefficients() {
    let run = run();
    let mut rng = Generator::new(0xa25dc4);
    let factors: Vec<_> = [(89, 3), (113, 5)]
        .into_iter()
        .map(|(degree, leading)| {
            let mut coefficients = vec![integer(2)];
            for _ in 1..degree {
                let high = 2 * rng.below(201) as i64 - 200;
                let low = 2 * rng.below(201) as i64 - 200;
                coefficients.push(integer(high).shift_left(110).add(&integer(low)));
            }
            coefficients.push(integer(leading));
            (IntegerPolynomial::new(coefficients), 1)
        })
        .collect();
    let input = factors[0].0.multiply(&factors[1].0, &run).unwrap();
    let result = input.factor(&run).unwrap();
    assert_eq!(result.factors, factors);
    assert!(result.check(&input, &run).unwrap());
}

#[test]
fn incompatible_modular_degrees_exclude_every_split() {
    let _test = verin_test_support::start();
    // Modulo 2: x(x³+x+1); modulo 3: (x²+1)(x²+x+2).
    // Neither image is irreducible, but the degree patterns are disjoint.
    let run = run();
    let input = polynomial(&[2, 1, 3, -2, 1]);
    let result = input.factor(&run).unwrap();
    assert!(result.check(&input, &run).unwrap());
    assert_eq!(result.factors, vec![(input, 1)]);
    assert!(matches!(
        result.evidence.as_slice(),
        [verin_polynomials::IrreducibilityEvidence::DegreePatterns { .. }]
    ));
}

#[test]
fn nonmonic_factors_of_unequal_degree() {
    let _test = verin_test_support::start();
    // The cubic is Eisenstein at 2. The shorter modular subset need
    // not correspond to the factor of lower degree.
    let run = run();
    let factors = [polynomial(&[-1, 2]), polynomial(&[2, 2, 0, 3])];
    let input = factors[0].multiply(&factors[1], &run).unwrap();
    let result = input.factor(&run).unwrap();
    assert!(result.check(&input, &run).unwrap());
    assert_eq!(result.factors, factors.map(|factor| (factor, 1)));
}

#[test]
fn split_nonmonic_product_of_distinct_rational_linear_factors() {
    let _test = verin_test_support::start();
    let run = run();
    let expected: Vec<_> = [1, 3, 5, 7, 9, 11, 13, 15]
        .into_iter()
        .rev()
        .map(|odd| (polynomial(&[-odd, 2]), 1))
        .collect();
    let input = expected
        .iter()
        .fold(polynomial(&[1]), |product, (factor, _)| {
            product.multiply(factor, &run).unwrap()
        });
    let result = input.factor(&run).unwrap();
    assert_eq!(result.factors, expected);
    assert!(result.check(&input, &run).unwrap());
}

#[test]
fn every_reported_divisor_leaves_an_exact_retryable_quotient() {
    use std::time::Duration;
    use verin_execution::{CancelToken, Clock, EngineMemory, FakeClock, Limits, Run};

    let _test = verin_test_support::start();
    for coefficients in [[0, -2, 1, 1], [0, 6, -5, 1], [0, -1, 0, 1]] {
        let input = polynomial(&coefficients);
        let clock = FakeClock::new();
        let limit = Duration::from_secs(1);
        let limited = Run::new(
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
        let stopped = input.factor_observing(
            &limited,
            Some(&mut saved),
            Some(&mut || {
                clock.advance(limit);
            }),
        );
        assert!(matches!(
            stopped,
            Err(verin_polynomials::PolynomialError::Interrupted(_))
        ));
        let saved = saved.expect("the discovered divisor survives a stop");
        assert_eq!(saved.content, integer(1));
        let [layer] = &saved.layers[..] else {
            panic!("expected one square-free layer")
        };
        assert_eq!(layer.multiplicity, 1);
        let ([factor], [rest]) = (&layer.factors[..], &layer.pending[..]) else {
            panic!("expected a divisor and its quotient");
        };
        let fresh = run();
        assert_eq!(factor.multiply(rest, &fresh).unwrap(), input);
        let mut resumed = rest.factor(&fresh).unwrap().factors;
        resumed.push((factor.clone(), 1));
        let full = input.factor(&fresh).unwrap();
        assert_eq!(resumed.len(), full.factors.len());
        assert!(resumed.iter().all(|piece| full.factors.contains(piece)));
    }
}

#[test]
#[ignore = "slow: dense nonmonic factorization above degree 256"]
fn dense_eisenstein_product_with_distinct_degrees() {
    use verin_execution::{CancelToken, Clock, EngineMemory, Limits, Run};

    for (sizes, multiplicities, check_single_thread) in [
        ([23, 73, 179], [1, 1, 1], false),
        ([23, 73, 179], [2, 1, 1], false),
        ([211, 367, 449], [1, 1, 1], false),
        ([313, 541, 739], [1, 1, 1], true),
    ] {
        let mut rng = Generator::new(0x8dde_9734);
        let factors: Vec<_> = sizes
            .into_iter()
            .zip([5, 7, 3])
            .zip(multiplicities)
            .map(|((degree, leading), multiplicity)| {
                // Eisenstein at 2 determines the expected irreducible factors
                // independently of any modular elimination or lift strategy.
                let mut coefficients = vec![2];
                for _ in 1..degree {
                    coefficients.push(2 * rng.below(17) as i64 - 16);
                }
                coefficients.push(leading);
                (polynomial(&coefficients), multiplicity)
            })
            .collect();
        super::assert_reference_factorization(integer(1), &factors);
        if check_single_thread {
            let serial = Run::new(
                Limits::default(),
                Clock::system(),
                CancelToken::new(),
                EngineMemory::new(),
                1,
            );
            let input = super::reference_product(integer(1), &factors);
            let result = input.factor(&serial).unwrap();
            assert_eq!(result.content, integer(1));
            assert_eq!(result.factors, factors);
        }
    }
}

#[test]
#[ignore = "slow: repeated nonmonic factors with 151-bit leading coefficients"]
fn repeated_nonlinear_factors_with_wide_leading_coefficients() {
    let _test = verin_test_support::start();
    let wide = integer(1).shift_left(150).add(&integer(1));
    // Both quadratics are primitive Eisenstein polynomials at 2, but
    // the leading coefficient of the layer is much wider than a word.
    let factors = [
        (
            IntegerPolynomial::new(vec![integer(-2), integer(4), wide.clone()]),
            2,
        ),
        (
            IntegerPolynomial::new(vec![integer(2), integer(-2), wide.add(&integer(2))]),
            2,
        ),
    ];
    super::assert_reference_factorization(integer(-30), &factors);
}

#[test]
#[ignore = "slow: certifying a quadratic assembled from two modular leaves"]
fn irreducible_quadratic_reuses_exclusion_of_its_modular_singletons() {
    // Discriminant -1143 over Q, but two distinct linear factors mod 2.
    // The companion is Eisenstein at 3 and irreducible mod 2; hence the
    // quadratic can be split out by lifting the complementary singleton.
    let mut companion = [0; 32];
    companion[0] = 105;
    companion[3] = 105;
    companion[31] = 1;
    let factors = [(polynomial(&[286, -1, 1]), 1), (polynomial(&companion), 1)];
    super::assert_reference_factorization(integer(1), &factors);
}

#[test]
#[ignore = "slow: tests distinct irreducible factors of products through degree 1500"]
fn seeded_high_degree_products_reconstruct_their_factors() {
    let run = run();
    let mut rng = Generator::new(0xb762_5ad1);
    for max_degree in [521, 997, 1499] {
        let degree = max_degree - rng.below(4) as usize;
        // Eisenstein over Z with randomized low coefficients. Multiply by
        // an independent random linear factor before asking for the split.
        let mut coefficients = vec![0; degree + 1];
        coefficients[0] = -2;
        for _ in 0..4 {
            coefficients[1 + rng.below(8) as usize] = 2 * (1 + rng.below(5) as i64);
        }
        coefficients[degree] = 1;
        let large = polynomial(&coefficients);
        let linear = polynomial(&[-1 - rng.below(5) as i64, 1]);
        let input = linear.multiply(&large, &run).unwrap();
        let got = input
            .factor(&run.within(std::time::Duration::from_secs(12)))
            .unwrap();
        assert!(got.check(&input, &run).unwrap());
        assert_eq!(got.factors, [(linear, 1), (large, 1)]);
    }
}

#[test]
#[ignore = "slow: a product of 33 linear factors"]
fn nonmonic_product_with_more_than_thirty_two_linear_factors() {
    let _test = verin_test_support::start();
    let run = run();
    let factors = std::iter::once((polynomial(&[-33, 2]), 1))
        .chain((1..=32).rev().map(|i| (polynomial(&[-i, 1]), 1)))
        .collect::<Vec<_>>();
    let input = factors
        .iter()
        .fold(polynomial(&[1]), |product, (factor, _)| {
            product.multiply(factor, &run).unwrap()
        });
    assert_eq!(input.factor(&run).unwrap().factors, factors);
}

#[test]
#[ignore = "slow: factors degree-520 products with many modular factors"]
fn large_products_with_many_linear_factors() {
    let _test = verin_test_support::start();
    let run = run();
    let mut factors = (1..=519)
        .rev()
        .map(|i| (polynomial(&[-i, 1]), 1))
        .collect::<Vec<_>>();
    let product = factors
        .iter()
        .fold(polynomial(&[1]), |product, (factor, _)| {
            product.multiply(factor, &run).unwrap()
        });
    let linear = polynomial(&[-520, 1]);
    let input = product.multiply(&linear, &run).unwrap();
    let budget = || run.within(std::time::Duration::from_secs(120));
    factors.insert(0, (linear, 1));
    let result = input.factor(&budget()).unwrap();
    assert_eq!(result.content, integer(1));
    assert_eq!(result.factors, factors);
    factors.remove(0);

    // The quadratic is irreducible, and at good primes where it stays
    // irreducible the modular image has many leaves but is not fully split.
    let quadratic = polynomial(&[1, 0, 2]);
    let input = product.multiply(&quadratic, &run).unwrap();
    factors.push((quadratic, 1));
    let result = input.factor(&budget()).unwrap();
    assert_eq!(result.content, integer(1));
    assert_eq!(result.factors, factors);
}

fn product_with_split_reductions(degree: usize, count: i64) {
    let _test = verin_test_support::start();
    let run = run();
    // Each factor is Eisenstein at 2. Many split into several modular
    // factors in each usable reduction of the product.
    let factors: Vec<_> = (0..count)
        .map(|k| {
            let mut coefficients = vec![0; degree + 1];
            coefficients[0] = 4 * k + 2;
            coefficients[degree] = 1;
            (polynomial(&coefficients), 1)
        })
        .collect();
    let input = factors
        .iter()
        .fold(polynomial(&[1]), |p, (f, _)| p.multiply(f, &run).unwrap());
    let budget = run.within(std::time::Duration::from_secs(180));
    let result = input.factor(&budget).unwrap();
    assert_eq!(result.content, integer(1));
    assert_eq!(result.factors, factors);
}

#[test]
#[ignore = "slow: recombines hundreds of modular factors into irreducible cubics"]
fn large_product_of_cubics_with_split_reductions() {
    product_with_split_reductions(3, 180);
}

#[test]
#[ignore = "slow: recombines hundreds of modular factors into irreducible quartics"]
fn large_product_of_quartics_with_split_reductions() {
    product_with_split_reductions(4, 130);
}

/// Two long irreducible factors with wide coefficients, so that the lift
/// works at a high precision and divides by long monic polynomials.
#[test]
#[ignore = "slow: lift two factors of degree above 128 to a high precision"]
fn long_factors_with_wide_coefficients() {
    let run = run();
    let mut generator = Generator::new(0x11f7);
    let mut eisenstein = |degree: usize, constant: i64| {
        let mut coefficients = vec![integer(constant)];
        for _ in 1..degree {
            let value = generator.coefficient(1);
            coefficients.push(value.multiply(&integer(2), &run).unwrap());
        }
        coefficients.push(integer(1));
        IntegerPolynomial::new(coefficients)
    };
    let (left, right) = (eisenstein(140, 2), eisenstein(150, -6));
    let input = left.multiply(&right, &run).unwrap();
    let result = input.factor(&run).unwrap();
    assert_eq!(result.content, integer(1));
    assert_eq!(result.factors, vec![(left, 1), (right, 1)]);
}

fn leading_coefficient_below_a_prime_power(constants: &[i64]) {
    let _test = verin_test_support::start();
    let run = run();
    // 11^6 - 1 is divisible by 2, 3, 5, and 7, so 11 is the first good
    // prime, and the leading coefficient is -1 modulo 11^6, the modulus of
    // the short trial lift.
    for &constant in constants {
        let mut input = polynomial(&[-constant, 1_771_560]);
        let roots: Vec<i64> = [1, 2, 3, 4, 5, -1, -2, -3, -4, -5]
            .into_iter()
            .filter(|root| (root + constant) % 11 != 0)
            .take(8)
            .collect();
        for root in &roots {
            input = input.multiply(&polynomial(&[-root, 1]), &run).unwrap();
        }
        let result = input.factor(&run).unwrap();
        assert!(result.check(&input, &run).unwrap());
        assert_eq!(result.factors.len(), 9);
        for (factor, multiplicity) in &result.factors {
            assert_eq!((factor.degree(), *multiplicity), (Some(1), 1));
            assert!(!factor.leading_coefficient().is_negative());
        }
    }
}

/// With this constant a factor was centered to a negative one.
#[test]
fn leading_coefficient_just_below_a_prime_power_keeps_positive_factors() {
    leading_coefficient_below_a_prime_power(&[43]);
}

/// The constants reach every residue modulo 11.
#[test]
#[ignore = "slow: ten products of nine factors"]
fn leading_coefficient_just_below_a_prime_power_with_every_residue() {
    leading_coefficient_below_a_prime_power(&[1, 13, 47, 59, 71, 17, 29, 41, 31, 43]);
}
