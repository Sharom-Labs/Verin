//! Root isolation: intervals and boxes hold exactly one root each (by the
//! independent Sturm and winding counts), are disjoint, and come in root
//! order.

use cedar_arithmetic::Rational;
use cedar_polynomials::{ComplexBox, IntegerPolynomial, RealInterval, RootIsolation};

use crate::support::{CASES, Generator, polynomial, rational, run};

fn isolate(p: &IntegerPolynomial) -> RootIsolation {
    p.isolate_roots(&run()).unwrap()
}

/// Every interval isolates one root by Sturm's count and a sign change;
/// intervals ascend without overlap; boxes hold one root each and do not
/// overlap; the total is the degree.
fn assert_isolation(p: &IntegerPolynomial, isolation: &RootIsolation) {
    let run = run();
    for interval in &isolation.real {
        if interval.is_exact() {
            assert_eq!(p.sign_at(&interval.lower, &run).unwrap(), 0);
        } else {
            let low = p.sign_at(&interval.lower, &run).unwrap();
            let high = p.sign_at(&interval.upper, &run).unwrap();
            assert_eq!(low * high, -1, "{p:?} {interval:?}");
            let count = p
                .real_root_count(Some(&interval.lower), Some(&interval.upper), &run)
                .unwrap();
            assert_eq!(count, Some(1));
        }
    }
    for pair in isolation.real.windows(2) {
        assert!(pair[0].upper <= pair[1].lower);
        assert!(pair[0].upper < pair[1].upper);
    }
    assert_eq!(
        p.real_root_count(None, None, &run).unwrap(),
        Some(isolation.real.len())
    );
    for (index, area) in isolation.complex.iter().enumerate() {
        assert!(area.imaginary_lower.signum() >= 0 || area.imaginary_upper.signum() <= 0);
        assert_eq!(p.complex_root_count(area, &run).unwrap(), Some(1));
        for other in &isolation.complex[index + 1..] {
            assert!(disjoint(area, other), "{area:?} {other:?}");
        }
    }
    for pair in isolation.complex.chunks(2) {
        assert_eq!(pair[0].conjugate(), pair[1]);
        assert!(pair[0].imaginary_upper.signum() < 0);
    }
    assert_eq!(isolation.len(), p.degree().unwrap());
}

fn disjoint(a: &ComplexBox, b: &ComplexBox) -> bool {
    a.real_upper <= b.real_lower
        || b.real_upper <= a.real_lower
        || a.imaginary_upper <= b.imaginary_lower
        || b.imaginary_upper <= a.imaginary_lower
}

#[test]
fn square_root_of_two_is_isolated_and_refined() {
    let _guard = cedar_test_support::start();
    let p = polynomial(&[-2, 0, 1]);
    let isolation = isolate(&p);
    assert_isolation(&p, &isolation);
    assert_eq!(isolation.real.len(), 2);
    let refined = p.refine_real_root(&isolation.real[1], 40, &run()).unwrap();
    let width = refined.upper.subtract(&refined.lower, &run()).unwrap();
    assert!(width <= rational(1, 1 << 40));
    // 1.41421356237... lies inside.
    assert!(refined.lower < rational(141_421_356_238, 100_000_000_000));
    assert!(refined.upper > rational(141_421_356_237, 100_000_000_000));
}

#[test]
fn rational_roots_are_exact_or_isolated() {
    let _guard = cedar_test_support::start();
    // (x - 1)(x - 2)(x - 3)(2x + 1)
    let p = polynomial(&[-6, 11, -6, 1])
        .multiply(&polynomial(&[1, 2]), &run())
        .unwrap();
    let isolation = isolate(&p);
    assert_isolation(&p, &isolation);
    let expected = [
        rational(-1, 2),
        rational(1, 1),
        rational(2, 1),
        rational(3, 1),
    ];
    for (interval, root) in isolation.real.iter().zip(expected) {
        assert!(interval.lower <= root && root <= interval.upper);
    }
}

#[test]
fn zero_is_an_exact_root() {
    let _guard = cedar_test_support::start();
    let p = polynomial(&[0, -2, 0, 1]);
    let isolation = isolate(&p);
    assert_isolation(&p, &isolation);
    assert_eq!(
        isolation.real[1],
        RealInterval {
            lower: Rational::ZERO,
            upper: Rational::ZERO
        }
    );
}

#[test]
fn cube_root_of_two_has_a_conjugate_pair() {
    let _guard = cedar_test_support::start();
    let p = polynomial(&[-2, 0, 0, 1]);
    let isolation = isolate(&p);
    assert_isolation(&p, &isolation);
    assert_eq!(isolation.real.len(), 1);
    // Real part -2^(1/3)/2 ≈ -0.63.
    let pair = &isolation.complex[0];
    assert!(pair.real_upper > rational(-63, 100) && pair.real_lower < rational(-62, 100));
}

#[test]
fn equal_real_parts_order_by_imaginary_magnitude() {
    let _guard = cedar_test_support::start();
    // x^4 + 4x^2 + 2: roots ±i·sqrt(2 ∓ sqrt(2)), all with real part 0.
    let p = polynomial(&[2, 0, 4, 0, 1]);
    let isolation = isolate(&p);
    assert_isolation(&p, &isolation);
    let inner = &isolation.complex[1];
    let outer = &isolation.complex[3];
    assert!(inner.imaginary_upper <= outer.imaginary_lower);
}

#[test]
fn roots_of_unity_order_by_real_part() {
    let _guard = cedar_test_support::start();
    // x^4 + 1: real parts -1/√2 (first pair) and 1/√2.
    let p = polynomial(&[1, 0, 0, 0, 1]);
    let isolation = isolate(&p);
    assert_isolation(&p, &isolation);
    assert!(isolation.complex[1].real_upper <= isolation.complex[2].real_lower);
    assert!(isolation.complex[0].real_upper.signum() <= 0);
}

#[test]
fn refined_boxes_still_isolate() {
    let _guard = cedar_test_support::start();
    let p = polynomial(&[-1, -1, 0, 1]);
    let isolation = isolate(&p);
    let area = p
        .refine_complex_root(&isolation.complex[1], 20, &run())
        .unwrap();
    assert_eq!(p.complex_root_count(&area, &run()).unwrap(), Some(1));
    let width = area.real_upper.subtract(&area.real_lower, &run()).unwrap();
    assert!(width <= rational(1, 1 << 20));
}

#[test]
fn random_square_free_polynomials_are_isolated() {
    let _guard = cedar_test_support::start();
    let mut generator = Generator::new(0x0a1b_2c3d);
    let mut done = 0;
    // A third of the usual cases keeps the debug build under 1 ms.
    while done < CASES / 3 {
        let p = generator.small_polynomial(6, 9);
        if p.degree().unwrap_or(0) < 1 {
            continue;
        }
        let square_free = p.square_free_part(&run()).unwrap();
        let isolation = isolate(&square_free);
        assert_isolation(&square_free, &isolation);
        done += 1;
    }
}

#[test]
fn high_precision_refinement_keeps_one_root() {
    let _guard = cedar_test_support::start();
    let p = polynomial(&[-1, -1, 0, 1]);
    let isolation = isolate(&p);
    let real = p.refine_real_root(&isolation.real[0], 200, &run()).unwrap();
    let width = real.upper.subtract(&real.lower, &run()).unwrap();
    assert!(width <= rational(1, 1).divide(&power_of_two(200), &run()).unwrap());
    assert_eq!(
        p.sign_at(&real.lower, &run()).unwrap() * p.sign_at(&real.upper, &run()).unwrap(),
        -1
    );
    let area = p
        .refine_complex_root(&isolation.complex[0], 200, &run())
        .unwrap();
    assert_eq!(p.complex_root_count(&area, &run()).unwrap(), Some(1));
    let height = area
        .imaginary_upper
        .subtract(&area.imaginary_lower, &run())
        .unwrap();
    assert!(height <= rational(1, 1).divide(&power_of_two(200), &run()).unwrap());
}

fn power_of_two(bits: u64) -> Rational {
    Rational::from_integer(cedar_arithmetic::Integer::ONE.shift_left(bits))
}

#[test]
#[ignore = "slow: the exact tie test takes a degree-64 resultant (about 140 ms in debug)"]
fn irrational_equal_real_parts_are_decided_exactly() {
    let _guard = cedar_test_support::start();
    // Roots ±√2 ± ⅈ and ±√2 ± ⅈ√2: pairs share the irrational real parts ±√2.
    let p = polynomial(&[144, 0, -32, 0, 25, 0, -2, 0, 1]);
    let isolation = isolate(&p);
    assert_isolation(&p, &isolation);
    // Within each real part, |imaginary part| 1 before √2.
    for group in isolation.complex.chunks(4) {
        assert!(group[1].imaginary_upper <= group[3].imaginary_lower);
        assert!(
            group[1].real_lower < group[3].real_upper && group[3].real_lower < group[1].real_upper
        );
    }
    assert!(isolation.complex[3].real_upper <= isolation.complex[4].real_lower);
}
