mod cyclotomic;
mod products;
mod swinnerton_dyer;

use crate::support::{expired_run, integer, polynomial, rational, rational_polynomial, run};
use verin_arithmetic::Integer;
use verin_polynomials::{IntegerPolynomial, PolynomialError, RationalPolynomial};

// Deliberately bypass polynomial multiplication (including dispatch to
// packed/transform products) and the factorization's own check method.
fn reference_product(
    content: Integer,
    factors: &[(IntegerPolynomial, usize)],
) -> IntegerPolynomial {
    let run = run();
    let mut product = vec![content];
    for (factor, multiplicity) in factors {
        let coefficients = factor.coefficients();
        for _ in 0..*multiplicity {
            let mut next = vec![Integer::ZERO; product.len() + coefficients.len() - 1];
            for (i, a) in product.iter().enumerate() {
                for (j, b) in coefficients.iter().enumerate() {
                    next[i + j] = next[i + j].add(&a.multiply(b, &run).unwrap());
                }
            }
            product = next;
        }
    }
    IntegerPolynomial::new(product)
}

fn assert_reference_factorization(content: Integer, expected: &[(IntegerPolynomial, usize)]) {
    let input = reference_product(content.clone(), expected);
    let actual = input.factor(&run()).unwrap();
    assert_eq!(
        reference_product(actual.content.clone(), &actual.factors),
        input
    );
    assert_eq!(actual.content, content);
    assert_eq!(actual.factors, expected);
}

#[test]
fn constants_including_zero() {
    let _test = verin_test_support::start();
    let run = run();
    for value in [0, 1, -1, 17, -54] {
        let input = polynomial(&[value]);
        let result = input.factor(&run).unwrap();
        assert_eq!(result.content, integer(value));
        assert!(result.factors.is_empty());
        assert!(result.check(&input, &run).unwrap());
        let input = RationalPolynomial::constant(rational(value, 7));
        let result = input.factor(&run).unwrap();
        assert_eq!(result.content, rational(value, 7));
        assert!(result.factors.is_empty());
        assert!(result.check(&input, &run).unwrap());
    }
}

#[test]
fn signed_content_multiplicities_and_factor_order() {
    let _test = verin_test_support::start();
    let run = run();
    // -6 x (x-2)^2 (3x+1)^2
    let input = polynomial(&[0, -24, -120, -78, 180, -54]);
    let mut result = input.factor(&run).unwrap();
    assert_eq!(result.content, integer(-6));
    assert_eq!(
        result.factors,
        vec![
            (polynomial(&[-2, 1]), 2),
            (IntegerPolynomial::variable(), 1),
            (polynomial(&[1, 3]), 2)
        ]
    );
    assert!(result.check(&input, &run).unwrap());
    result.factors[0].1 = usize::MAX;
    assert!(!result.check(&input, &run).unwrap());
    result.content = integer(6);
    result.factors[0].1 = 2;
    assert!(!result.check(&input, &run).unwrap());
}

#[test]
fn rational_normalization() {
    let _test = verin_test_support::start();
    let run = run();
    // -3/7 (x - 1/2) (x + 2/3)
    let input = rational_polynomial(&[(1, 7), (-1, 14), (-3, 7)]);
    let mut result = input.factor(&run).unwrap();
    assert_eq!(result.content, rational(-3, 7));
    assert_eq!(
        result.factors,
        vec![
            (rational_polynomial(&[(-1, 2), (1, 1)]), 1),
            (rational_polynomial(&[(2, 3), (1, 1)]), 1)
        ]
    );
    assert!(result.check(&input, &run).unwrap());
    result.content = rational(3, 7);
    assert!(!result.check(&input, &run).unwrap());
}

#[test]
fn expired_runs_interrupt_search_and_check() {
    let _test = verin_test_support::start();
    let expired = expired_run();
    let input = polynomial(&[-1, 0, 1]);
    assert!(matches!(
        input.factor(&expired),
        Err(PolynomialError::Interrupted(_))
    ));
    let result = input.factor(&run()).unwrap();
    assert!(matches!(
        result.check(&input, &expired),
        Err(PolynomialError::Interrupted(_))
    ));
    let input = RationalPolynomial::from_integer_polynomial(&input);
    assert!(matches!(
        input.factor(&expired),
        Err(PolynomialError::Interrupted(_))
    ));
    let result = input.factor(&run()).unwrap();
    assert!(matches!(
        result.check(&input, &expired),
        Err(PolynomialError::Interrupted(_))
    ));
}

#[test]
#[ignore = "slow: checks exact high-degree factorization with a resource budget"]
fn high_degree_eisenstein_binomials_factor() {
    for degree in [999, 1001, 1499] {
        let mut terms = vec![Integer::ZERO; degree + 1];
        terms[0] = integer(-2);
        terms[degree] = Integer::ONE;
        let input = IntegerPolynomial::new(terms);
        let actual = input
            .factor(&run().within(std::time::Duration::from_secs(3)))
            .unwrap();
        assert_eq!(actual.content, Integer::ONE);
        assert_eq!(actual.factors, [(input, 1)]);
    }
}

#[test]
#[ignore = "slow: checks shifted and reciprocal Eisenstein and reducible high-degree binomials"]
fn shifted_reciprocal_and_reducible_binomials() {
    use crate::support::Generator;

    let run = run();
    let mut rng = Generator::new(0x9ac4_1542);
    let binomial = |constant, degree, leading| {
        let mut coefficients = vec![Integer::ZERO; degree + 1];
        coefficients[0] = integer(constant);
        coefficients[degree] = integer(leading);
        IntegerPolynomial::new(coefficients)
    };
    let shifted = polynomial(&[1, 1])
        .power(128, &run)
        .unwrap()
        .subtract(&polynomial(&[2]));
    for irreducible in [shifted, binomial(-1, 1001, 2), binomial(-49, 1499, 1)] {
        let got = irreducible
            .factor(&run.within(std::time::Duration::from_secs(3)))
            .unwrap();
        assert_eq!(got.factors, [(irreducible, 1)]);
    }
    for limit in [260, 503, 750] {
        let n = limit - rng.below(7) as usize;
        let p = [2, 3, 5, 7][rng.below(4) as usize];
        let input = binomial(-p * p, 2 * n, 1);
        let got = input
            .factor(&run.within(std::time::Duration::from_secs(3)))
            .unwrap();
        assert!(got.check(&input, &run).unwrap());
        assert_eq!(
            got.factors,
            [(binomial(-p, n, 1), 1), (binomial(p, n, 1), 1)]
        );
    }
    // Capelli's extra obstruction when 4 divides the degree and q = -4.
    let input = binomial(4, 1500, 1);
    let expected = [-2, 2].map(|middle| {
        let mut coefficients = vec![Integer::ZERO; 751];
        coefficients[0] = integer(2);
        coefficients[375] = integer(middle);
        coefficients[750] = Integer::ONE;
        (IntegerPolynomial::new(coefficients), 1)
    });
    let got = input
        .factor(&run.within(std::time::Duration::from_secs(3)))
        .unwrap();
    assert!(got.check(&input, &run).unwrap());
    assert_eq!(got.factors, expected);
}

#[test]
fn irreducible_binomial_shortcuts_have_no_degree_ceiling() {
    let _test = verin_test_support::start();
    // Eisenstein at 2 in the first case; in the second, 9 is not a
    // p-th power for any prime p dividing the odd degree.
    for (degree, constant) in [(4100, -2), (4101, -9)] {
        let mut coefficients = vec![Integer::ZERO; degree + 1];
        coefficients[0] = integer(constant);
        coefficients[degree] = Integer::ONE;
        let input = IntegerPolynomial::new(coefficients);
        let run = run().within(std::time::Duration::from_millis(100));
        assert_eq!(input.factor(&run).unwrap().factors, [(input, 1)]);
    }
}

#[test]
#[ignore = "slow: verifies exact factors of shifted and repeated high-degree inputs"]
fn high_degree_shortcuts_cover_square_free_layers_and_zero_roots() {
    let _test = verin_test_support::start();
    let run = run();
    let binomial = |degree| {
        let mut coefficients = vec![Integer::ZERO; degree + 1];
        coefficients[0] = integer(-2);
        coefficients[degree] = Integer::ONE;
        IntegerPolynomial::new(coefficients)
    };
    let prime_degree = binomial(4123);
    let repeated = binomial(999);
    let x = IntegerPolynomial::variable();
    let squared = repeated.power(2, &run).unwrap();
    let x_times = |n| x.multiply(&binomial(n), &run).unwrap();
    for (input, expected) in [
        (prime_degree.clone(), vec![(prime_degree, 1)]),
        (squared, vec![(repeated.clone(), 2)]),
        (x_times(999), vec![(x.clone(), 1), (repeated, 1)]),
        (x_times(1404), vec![(x.clone(), 1), (binomial(1404), 1)]),
    ] {
        assert_eq!(
            input
                .factor(&run.within(std::time::Duration::from_secs(3)))
                .unwrap()
                .factors,
            expected
        );
    }
}

#[test]
#[ignore = "slow: removes a small factor before testing a binomial of degree 4123"]
fn irreducible_binomial_remaining_after_recombination() {
    let _test = verin_test_support::start();
    let run = run();
    let mut coefficients = vec![Integer::ZERO; 4124];
    coefficients[0] = integer(-2);
    coefficients[4123] = Integer::ONE;
    let binomial = IntegerPolynomial::new(coefficients);
    let linear = polynomial(&[-1, 1]);
    let input = linear.multiply(&binomial, &run).unwrap();
    let budget = run.within(std::time::Duration::from_secs(120));
    assert_eq!(
        input.factor(&budget).unwrap().factors,
        [(linear, 1), (binomial, 1)]
    );
}
