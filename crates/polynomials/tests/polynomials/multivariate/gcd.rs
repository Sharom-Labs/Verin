//! Greatest common divisors of multivariate integer polynomials.

use verin_arithmetic::Integer;
use verin_execution::{CancelToken, Clock, EngineMemory, InterruptKind, Limits, Run};
use verin_polynomials::{Monomial, MonomialOrder, MultivariateIntegerPolynomial, PolynomialError};

use crate::support::{CASES, Generator, expired_run, integer, product, run, sparse};

type Polynomial = MultivariateIntegerPolynomial;

/// The gcd multiplies back with its cofactors and has a positive leading
/// coefficient.
fn assert_gcd(a: &Polynomial, b: &Polynomial) -> (Polynomial, Polynomial, Polynomial) {
    let (g, left, right) = a.gcd(b, &run()).unwrap();
    assert_eq!(g.multiply(&left, &run()).unwrap(), *a);
    assert_eq!(g.multiply(&right, &run()).unwrap(), *b);
    if let Some((_, coefficient)) = g.leading_term() {
        assert!(!coefficient.is_negative());
    }
    (g, left, right)
}

#[test]
fn difference_and_sum_of_squares() {
    let _test = verin_test_support::start();
    let a = sparse(2, "x^2 - y^2");
    let b = sparse(2, "x^2 + 2*x*y + y^2");
    let (g, left, right) = assert_gcd(&a, &b);
    assert_eq!(g, sparse(2, "x + y"));
    assert_eq!(left, sparse(2, "x - y"));
    assert_eq!(right, sparse(2, "x + y"));
}

#[test]
fn contents_and_signs() {
    let _test = verin_test_support::start();
    let a = sparse(3, "-6*x*y*z - 6*z");
    let b = sparse(3, "4*x^2*y^2*z - 4*z");
    let (g, _, _) = assert_gcd(&a, &b);
    assert_eq!(g, sparse(3, "2*x*y*z + 2*z"));
    let zero = Polynomial::zero(3, MonomialOrder::Lexicographic);
    let (g, left, right) = assert_gcd(&zero, &a);
    assert_eq!(g, a.negate());
    assert!(left.is_zero());
    assert_eq!(
        right,
        Polynomial::constant(3, MonomialOrder::Lexicographic, integer(-1))
    );
    let (g, _, _) = zero.gcd(&zero, &run()).unwrap();
    assert!(g.is_zero());
}

#[test]
fn coprime_polynomials_have_gcd_one() {
    let _test = verin_test_support::start();
    let a = sparse(3, "x^2*y + z + 1");
    let b = sparse(3, "x*z^2 - y");
    let (g, _, _) = assert_gcd(&a, &b);
    assert_eq!(
        g,
        Polynomial::constant(3, MonomialOrder::Lexicographic, Integer::ONE)
    );
}

#[test]
fn sparse_maximum_exponent_needs_no_dense_allocation() {
    let _test = verin_test_support::start();
    for left in ["x^4294967295 + x + 1", "x^4294967295 + x*y + x + 1"] {
        let left = sparse(2, left);
        let right = sparse(2, "y + 1");
        assert_eq!(
            left.gcd(&right, &run()).unwrap(),
            (sparse(2, "1"), left, right)
        );
    }
}

#[test]
fn inexact_trial_can_exceed_the_sparse_exponent_range() {
    let _test = verin_test_support::start();
    let left = sparse(2, "x^2147483649 + y^2147483648 + y + 1");
    let right = sparse(2, "x + y^2147483648 + y + 1");
    assert_eq!(
        left.gcd(&right, &run()).unwrap(),
        (sparse(2, "1"), left, right)
    );
}

#[test]
fn graded_order_is_kept() {
    let _test = verin_test_support::start();
    let order = MonomialOrder::GradedReverseLexicographic;
    let a = sparse(2, "x^2 - y^2").with_order(order);
    let b = sparse(2, "x*y + y^2").with_order(order);
    let (g, left, _) = assert_gcd(&a, &b);
    assert_eq!(g.order(), order);
    assert_eq!(g, sparse(2, "x + y").with_order(order));
    assert_eq!(left.order(), order);
}

#[test]
fn rings_must_match() {
    let _test = verin_test_support::start();
    let a = sparse(2, "x");
    let b = sparse(3, "x");
    assert_eq!(a.gcd(&b, &run()), Err(PolynomialError::DifferentRings));
}

#[test]
fn cancellation_is_reported() {
    let _test = verin_test_support::start();
    let a = sparse(2, "x^2 - y^2");
    let b = sparse(2, "x + y");
    assert!(matches!(
        a.gcd(&b, &expired_run()),
        Err(PolynomialError::Interrupted(_))
    ));
}

/// Huge coefficients push the heuristic past its size limit, so Brown's
/// modular algorithm combines many primes.
#[test]
#[ignore = "slow: about a hundred primes"]
fn huge_coefficients() {
    let big = "9".repeat(40);
    let common = sparse(3, &format!("{big}^50*x*y + z^2 - {big}"));
    let a = product(&[&common, &sparse(3, "x - y*z + 3")]);
    let b = product(&[&common, &sparse(3, "x*z + y^2")]);
    let (g, _, _) = assert_gcd(&a, &b);
    assert_eq!(g, common);
}

/// Degrees that make the dense modular algorithm interpolate in every
/// variable.
#[test]
#[ignore = "slow: dense trivariate products of degree 12"]
fn dense_common_factor() {
    let common = sparse(3, "x^4*y^3 + 2*z^4*x - 3*y^2*z + x*y*z^3 + 5");
    let a = product(&[&common, &common, &sparse(3, "x^3 + y^3 + z^3 + x*y*z - 1")]);
    let b = product(&[
        &common,
        &sparse(3, "x^2*y^2 - z + 7"),
        &sparse(3, "y - 2*x*z"),
    ]);
    let (g, _, _) = assert_gcd(&a, &b);
    assert_eq!(g, common);
}

#[test]
fn property_common_factors_are_recovered() {
    let _test = verin_test_support::start();
    let mut generator = Generator::new(0x6cd);
    for _ in 0..CASES / 4 {
        let common = generator.sparse_polynomial(2, 2, 2);
        let a = product(&[&common, &generator.sparse_polynomial(2, 2, 2)]);
        let b = product(&[&common, &generator.sparse_polynomial(2, 2, 2)]);
        let (g, left, right) = assert_gcd(&a, &b);
        if a.is_zero() || b.is_zero() {
            continue;
        }
        // The common factor divides the gcd, and the cofactors are coprime.
        assert!(g.divide_exact(&common, &run()).is_ok());
        let (unit, _, _) = left.gcd(&right, &run()).unwrap();
        assert_eq!(unit.total_degree(), Some(0));
    }
}

/// Six variables, where one input dividing the other is checked before
/// the heuristic gcd.
#[test]
fn property_small_gcds_in_six_variables() {
    let _test = verin_test_support::start();
    let mut generator = Generator::new(0x6a7);
    // Two coprime pairs and two with a common factor.
    for case in 0..4 {
        let common = generator.sparse_polynomial(6, 3, 2);
        let mut a = vec![common.clone()];
        let mut b = vec![common.clone()];
        for _ in 0..2 {
            a.push(generator.sparse_polynomial(6, 2, 2));
            b.push(generator.sparse_polynomial(6, 2, 2));
        }
        if case % 2 == 0 {
            // Coprime inputs.
            b[0] = generator.sparse_polynomial(6, 3, 2);
        }
        let a = product(&a.iter().collect::<Vec<_>>());
        let b = product(&b.iter().collect::<Vec<_>>());
        let (g, left, right) = assert_gcd(&a, &b);
        if a.is_zero() || b.is_zero() {
            continue;
        }
        if case % 2 == 1 {
            assert!(g.divide_exact(&common, &run()).is_ok());
        }
        let (unit, _, _) = left.gcd(&right, &run()).unwrap();
        assert_eq!(unit.total_degree(), Some(0));
    }
}

/// On a large dense grid, coprime inputs are proved so from univariate
/// images, one per variable.
#[test]
fn coprime_inputs_on_a_large_grid() {
    let _test = verin_test_support::start();
    let a = sparse(4, "x^9 + y^9 + z^9 + w^9 + x*y*z*w + 1");
    let b = sparse(4, "x^9*y + z^9*w + x - 3");
    let (g, left, right) = assert_gcd(&a, &b);
    assert_eq!(g.total_degree(), Some(0));
    assert_eq!((left, right), (a, b));
}

/// A tall constant keeps the heuristic gcd out, so Brown's algorithm runs
/// in four variables: after the first image the rest are sparse, and the
/// interpolated gcd is confirmed by trial division before the cofactors'
/// degrees would end it.
#[test]
fn tall_coefficients_take_sparse_images() {
    let _test = verin_test_support::start();
    let base = sparse(4, "x*y + z*w");
    let common = base
        .add(&Polynomial::constant(
            4,
            base.order(),
            Integer::ONE.shift_left(3200),
        ))
        .unwrap();
    let a = product(&[&common, &sparse(4, "x*w + y^2 + z + 1")]);
    let b = product(&[&common, &sparse(4, "z*y - x*w + 2")]);
    let (g, _, _) = assert_gcd(&a, &b);
    assert_eq!(g, common);
}

#[test]
#[ignore = "slow: a sweep of random gcds in four variables"]
fn property_sweep() {
    let mut generator = Generator::new(0x51ee);
    for _ in 0..400 {
        let common = generator.sparse_polynomial(4, 4, 3);
        let a = product(&[&common, &generator.sparse_polynomial(4, 4, 3)]);
        let b = product(&[&common, &generator.sparse_polynomial(4, 4, 3)]);
        let (g, left, right) = assert_gcd(&a, &b);
        assert!(g.divide_exact(&common, &run()).is_ok());
        let (unit, _, _) = left.gcd(&right, &run()).unwrap();
        assert_eq!(unit.total_degree(), Some(0));
    }
}

/// Exponents with a common step are deflated first.
#[test]
fn powers_of_variables() {
    let _test = verin_test_support::start();
    let common = sparse(3, "x^6 + y^6 + z^6 + 1");
    let a = product(&[&common, &sparse(3, "x^6 + y^6 + z^6 - 2")]);
    let b = product(&[&common, &sparse(3, "x^6 + y^6 + z^6 + 2")]);
    let (g, _, _) = assert_gcd(&a, &b);
    assert_eq!(g, common);
    let a = product(&[&sparse(2, "x^2 - y^4"), &sparse(2, "x^4 + y")]);
    let b = product(&[&sparse(2, "x^2 + y^2"), &sparse(2, "x^2 - y^4")]);
    let (g, _, _) = assert_gcd(&a, &b);
    assert_eq!(g, sparse(2, "x^2 - y^4"));
}

#[test]
fn spurious_integer_factors_of_the_images() {
    let _test = verin_test_support::start();
    let d = sparse(2, "x*y - 1");
    let a = product(&[&d, &sparse(2, "x*y + 3")]);
    let b = product(&[&d, &sparse(2, "x*y - 3")]);
    assert_gcd(&a, &b);
}

/// The variables in reverse order: the heuristic then evaluates them in a
/// different order, so a wrong (non-greatest) divisor on either path shows.
fn reversed(polynomial: &Polynomial) -> Polynomial {
    let terms = polynomial
        .terms()
        .iter()
        .map(|(monomial, coefficient)| {
            let mut exponents = monomial.exponents().to_vec();
            exponents.reverse();
            (Monomial::new(exponents), coefficient.clone())
        })
        .collect();
    Polynomial::new(polynomial.variable_count(), polynomial.order(), terms).unwrap()
}

/// Leading coefficients with roots, factors in the last variable alone, and
/// small heights: the cases the evaluation-point bound has to cover. The
/// gcd found with the variables reversed is the same.
fn check_variable_order(generator: &mut Generator, terms: usize) {
    let last_only = generator.sparse_polynomial(1, 2, 2);
    let last_only = Polynomial::new(
        3,
        MonomialOrder::Lexicographic,
        last_only
            .terms()
            .iter()
            .map(|(monomial, coefficient)| {
                let exponent = monomial.exponents()[0];
                (Monomial::new(vec![0, 0, exponent]), coefficient.clone())
            })
            .collect(),
    )
    .unwrap();
    let common = product(&[&last_only, &generator.sparse_polynomial(3, terms, 2)]);
    let a = product(&[&common, &generator.sparse_polynomial(3, terms, 2)]);
    let b = product(&[&common, &generator.sparse_polynomial(3, terms, 2)]);
    let (g, _, _) = assert_gcd(&a, &b);
    assert!(g.divide_exact(&common, &run()).is_ok());
    let (reversed_gcd, _, _) = assert_gcd(&reversed(&a), &reversed(&b));
    let back = reversed(&reversed_gcd);
    assert!(back == g || back == g.negate(), "{g:?} vs {back:?}");
}

#[test]
fn property_gcd_does_not_depend_on_the_variable_order() {
    let _test = verin_test_support::start();
    let mut generator = Generator::new(0x0bd3);
    for _ in 0..CASES / 4 {
        check_variable_order(&mut generator, 2);
    }
}

#[test]
#[ignore = "slow: a sweep of random trivariate gcds in both variable orders"]
fn property_sweep_of_variable_orders() {
    let mut generator = Generator::new(0x0bd4);
    for _ in 0..300 {
        check_variable_order(&mut generator, 4);
    }
}

/// SymPy's SparseNonMonicQuadratic shape in seven variables: seven
/// heuristic levels whose images grow at every level.
#[test]
fn many_variables_of_one_monomial() {
    let _test = verin_test_support::start();
    // `m + constant` with `m` the product of all seven variables.
    let shifted = |constant: i64| {
        let terms = vec![
            (Monomial::new(vec![1; 7]), Integer::ONE),
            (Monomial::new(vec![0; 7]), integer(constant)),
        ];
        Polynomial::new(7, MonomialOrder::Lexicographic, terms).unwrap()
    };
    let d = shifted(-1);
    let a = product(&[&d, &shifted(3)]);
    let b = product(&[&d, &shifted(-3)]);
    let (g, left, right) = assert_gcd(&a, &b);
    assert_eq!(g, d);
    assert_eq!(left, shifted(3));
    assert_eq!(right, shifted(-3));
}

fn modular_inputs() -> (Polynomial, Polynomial, Polynomial) {
    let linear = sparse(3, "1+x+y+z");
    // This degree and coefficient height reach both image batch paths.
    let seventh = product(&[&linear; 7]);
    let big = Integer::ONE.shift_left(6400);
    let common = seventh
        .add(&Polynomial::constant(3, seventh.order(), big))
        .unwrap();
    let left = sparse(3, "1+x+y");
    let right = sparse(3, "2+x+y");
    (common, left, right)
}

#[test]
#[ignore = "slow: dense Brown reconstruction at three thread counts"]
fn modular_images_return_identical_gcd_and_cofactors() {
    let (common, left, right) = modular_inputs();
    let a = product(&[&common, &left]);
    let b = product(&[&common, &right]);
    let expected = (common, left, right);
    for threads in [1, 2, 4] {
        let run = Run::new(
            Limits::default(),
            Clock::system(),
            CancelToken::new(),
            EngineMemory::new(),
            threads,
        );
        assert_eq!(a.gcd(&b, &run).unwrap(), expected);
    }
}

#[test]
#[ignore = "slow: interrupt a large modular gcd from another thread"]
fn modular_images_observe_host_cancellation() {
    let (common, left, right) = modular_inputs();
    // Keep both the gcd and a cofactor wide, so the calculation still
    // enters the prime-batch loop even if a small cofactor can be lifted.
    let right = right
        .add(&Polynomial::constant(
            3,
            right.order(),
            Integer::ONE.shift_left(6300),
        ))
        .unwrap();
    let a = product(&[&common, &left]);
    let b = product(&[&common, &right]);
    let token = CancelToken::new();
    let run = Run::new(
        Limits::default(),
        Clock::system(),
        token.clone(),
        EngineMemory::new(),
        4,
    );
    std::thread::scope(|scope| {
        scope.spawn(|| {
            std::thread::sleep(std::time::Duration::from_millis(5));
            token.cancel();
        });
        assert!(
            matches!(a.gcd(&b, &run), Err(PolynomialError::Interrupted(interrupt)) if interrupt.kind == InterruptKind::Cancelled)
        );
    });
}

#[test]
#[ignore = "slow: dense product and cofactor verification"]
fn dense_gcd_keeps_both_cofactors_after_leading_cancellation() {
    let run = run();
    let sum = sparse(3, "2*x - 3*y + z - 1");
    let mut common = Polynomial::constant(3, MonomialOrder::Lexicographic, Integer::ONE);
    for _ in 0..7 {
        common = common.multiply(&sum, &run).unwrap();
    }
    let a = common.add(&sparse(3, "z^3 - y + 5")).unwrap();
    let b = a.add(&sparse(3, "-3")).unwrap();
    let f = common.multiply(&a, &run).unwrap();
    let g = common.multiply(&b, &run).unwrap();
    assert_eq!(assert_gcd(&f, &g), (common, a, b));
}

#[test]
#[ignore = "slow: four-variable exact products and cofactors"]
fn monic_quadratics_with_nonconstant_linear_remainder() {
    let h = sparse(4, "y^9 + 3*z^17 + 2*w^21 + y^2*z + w + 1");
    let g = sparse(4, "x + y^12 + z^14 + w^17 + 7");
    let a = sparse(4, "x + y^19 + z^20 + w^22 + 2")
        .add(&h.power(2, &run()).unwrap())
        .unwrap();
    let b = a.add(&h).unwrap();
    let (result, left, right) = assert_gcd(&product(&[&g, &a]), &product(&[&g, &b]));
    assert_eq!((result, left, right), (g, a, b));
}

#[test]
#[ignore = "slow: dense weighted-coordinate products and cofactors"]
fn gcd_in_a_shared_linear_coordinate_recovers_signed_cofactors() {
    let power = sparse(3, "1 + x - 2*y + 3*z").power(5, &run()).unwrap();
    let common = power.add(&sparse(3, "1")).unwrap();
    let left = power.add(&sparse(3, "-3")).unwrap();
    let right = power.add(&sparse(3, "-5")).unwrap().negate();
    // The two signed cofactors sum to 2. They are primitive, so their
    // only common divisors over the integers are units.
    let a = product(&[&common, &left]);
    let b = product(&[&common, &right]);
    assert_eq!(assert_gcd(&a, &b), (common, left, right));
}

#[test]
fn sparse_univariate_gcd_fits_a_small_working_set() {
    let _test = verin_test_support::start();
    // x^3 = -1 modulo the divisor. The exponent is 4 mod 6, so
    // the remainder is 1 - x and the gcd over the rationals is 1.
    let a = sparse(1, "x^400000 + 1");
    let b = sparse(1, "x^3 + 1");
    let cap = verin_execution::process_resident_memory().map(|bytes| bytes + (4 << 20));
    let result = a.gcd(&b, &run().within_budget(None, cap)).unwrap();
    assert_eq!(result, (sparse(1, "1"), a, b));
}

#[test]
fn sparse_remainders_recover_a_nonconstant_gcd_and_both_cofactors() {
    let _test = verin_test_support::start();
    let a = sparse(1, "x^2000004 - x^2000003 + x - 1");
    let b = sparse(1, "x^3 - 1");
    assert_eq!(assert_gcd(&a, &b).0, sparse(1, "x - 1"));
}

#[test]
#[ignore = "slow: materializes the 100000-term quotient"]
fn sparse_inputs_can_have_large_affordable_cofactors() {
    let _test = verin_test_support::start();
    for (a, b) in [("x^20000 - 1", "x - 1"), ("x^100000 - 1", "x^3 - 1")] {
        let (g, l, _) = sparse(1, a).gcd(&sparse(1, b), &run()).unwrap();
        assert_eq!(g, sparse(1, "x - 1"));
        assert_eq!(l.terms().len(), if b == "x - 1" { 20000 } else { 100000 });
    }
}

/// A gcd whose leading coefficient in the main variable is one term and
/// whose other coefficients have enough terms for the quadratic
/// interpolation. Consecutive integers, and so the cofactors, are coprime.
#[test]
#[ignore = "slow: sparse images of a gcd with many terms"]
fn a_planted_gcd_with_many_terms_in_four_variables() {
    let run = run();
    let mut generator = Generator::new(8802);
    for _ in 0..20 {
        let body = generator.sparse_polynomial(4, 60, 6);
        let common = body.add(&sparse(4, "x^9*y")).unwrap();
        let left = generator
            .sparse_polynomial(4, 12, 4)
            .add(&sparse(4, "x^5*z + 3"))
            .unwrap();
        let right = left.add(&sparse(4, "1")).unwrap();
        let a = common.multiply(&left, &run).unwrap();
        let b = common.multiply(&right, &run).unwrap();
        let (gcd, cofactor_left, cofactor_right) = a.gcd(&b, &run).unwrap();
        assert_eq!(gcd.multiply(&cofactor_left, &run).unwrap(), a);
        assert_eq!(gcd.multiply(&cofactor_right, &run).unwrap(), b);
        assert!(gcd == common || gcd == common.negate());
    }
}

#[test]
fn huge_degrees_with_a_common_factor_decline_without_dense_powers() {
    let _test = verin_test_support::start();
    let common = sparse(2, "x + y + 1");
    for (left, right) in [
        ("x^1073741824 + y", "x^1073741824 + y + 1"),
        (
            "x^1073741824*y^1073741823 + y",
            "x^1073741824*y^1073741823 + y + 1",
        ),
    ] {
        let a = product(&[&sparse(2, left), &common]);
        let b = product(&[&sparse(2, right), &common]);
        match a.gcd(&b, &run()) {
            Ok((gcd, _, _)) => assert_eq!(gcd, common),
            Err(error) => assert_eq!(error, PolynomialError::Undecided),
        }
    }
}
