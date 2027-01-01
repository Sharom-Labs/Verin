//! Sparse multivariate polynomials over the integers.

use std::cmp::Ordering;

use verin_arithmetic::Integer;
use verin_polynomials::{Monomial, MonomialOrder, MultivariateIntegerPolynomial, PolynomialError};

use crate::support::{CASES, Generator, expired_run, hash_of, integer, run};

const LEX: MonomialOrder = MonomialOrder::Lexicographic;

fn term(exponents: &[u32], coefficient: i64) -> (Monomial, Integer) {
    (Monomial::new(exponents.to_vec()), integer(coefficient))
}

#[test]
fn normal_form_is_unique() {
    let _test = verin_test_support::start();
    let a = MultivariateIntegerPolynomial::new(
        2,
        LEX,
        vec![
            term(&[0, 1], 2),
            term(&[1, 0], 1),
            term(&[0, 1], -2),
            term(&[2, 0], 0),
        ],
    )
    .unwrap();
    let b = MultivariateIntegerPolynomial::new(2, LEX, vec![term(&[1, 0], 1)]).unwrap();
    assert_eq!(a, b);
    assert_eq!(hash_of(&a), hash_of(&b));
    assert_eq!(a.terms().len(), 1);
    assert_eq!(
        MultivariateIntegerPolynomial::new(2, LEX, vec![term(&[1], 1)]),
        Err(PolynomialError::DifferentRings)
    );
    let mut generator = Generator::new(410);
    for _ in 0..CASES {
        let order = generator.order();
        let p = generator.multivariate_integer(order, 6);
        for pair in p.terms().windows(2) {
            assert_eq!(pair[0].0.compare(&pair[1].0, order), Ordering::Greater);
        }
        assert!(p.terms().iter().all(|(_, c)| !c.is_zero()));
        let mut reversed = p.terms().to_vec();
        reversed.reverse();
        assert_eq!(
            MultivariateIntegerPolynomial::new(3, order, reversed).unwrap(),
            p
        );
    }
}

#[test]
fn large_sums_have_a_canonical_normal_form() {
    let _test = verin_test_support::start();
    // Reordering a large sum or appending opposite terms cannot change
    // its canonical value, even with exponents crossing binary widths.
    let grid = (0..28).flat_map(|x| (0..22).map(move |y| term(&[x * 7, y * 13], 1)));
    let grid: Vec<_> = grid.collect();
    let expected = MultivariateIntegerPolynomial::new(2, LEX, grid.clone()).unwrap();
    let permuted = grid.iter().rev().cloned().chain(
        grid.iter()
            .flat_map(|(m, _)| [(m.clone(), integer(9)), (m.clone(), integer(-9))]),
    );
    assert_eq!(
        MultivariateIntegerPolynomial::new(2, LEX, permuted.collect()).unwrap(),
        expected
    );
}

#[test]
fn ring_laws() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(411);
    for _ in 0..CASES {
        let order = generator.order();
        let a = generator.multivariate_integer(order, 5);
        let b = generator.multivariate_integer(order, 5);
        let c = generator.multivariate_integer(order, 5);
        assert_eq!(a.add(&b).unwrap(), b.add(&a).unwrap());
        assert_eq!(a.subtract(&b).unwrap().add(&b).unwrap(), a);
        assert!(a.add(&a.negate()).unwrap().is_zero());
        let ab = a.multiply(&b, &run).unwrap();
        assert_eq!(ab, a.multiply_schoolbook(&b, &run).unwrap());
        assert_eq!(ab, b.multiply(&a, &run).unwrap());
        assert_eq!(
            ab.multiply(&c, &run).unwrap(),
            a.multiply(&b.multiply(&c, &run).unwrap(), &run).unwrap()
        );
        assert_eq!(
            a.multiply(&b.add(&c).unwrap(), &run).unwrap(),
            ab.add(&a.multiply(&c, &run).unwrap()).unwrap()
        );
        let point: Vec<Integer> = (0..3)
            .map(|_| integer(generator.below(7) as i64 - 3))
            .collect();
        assert_eq!(
            ab.evaluate(&point, &run).unwrap(),
            a.evaluate(&point, &run)
                .unwrap()
                .multiply(&b.evaluate(&point, &run).unwrap(), &run)
                .unwrap()
        );
        let variable = generator.below(3) as usize;
        let product_rule = a
            .derivative(variable, &run)
            .unwrap()
            .multiply(&b, &run)
            .unwrap()
            .add(
                &a.multiply(&b.derivative(variable, &run).unwrap(), &run)
                    .unwrap(),
            )
            .unwrap();
        assert_eq!(ab.derivative(variable, &run).unwrap(), product_rule);
    }
}

#[test]
fn exact_division_recovers_factors() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(412);
    for _ in 0..CASES {
        let order = generator.order();
        let a = generator.multivariate_integer(order, 4);
        let b = generator.multivariate_integer(order, 4);
        if b.is_zero() {
            continue;
        }
        let product = a.multiply(&b, &run).unwrap();
        assert_eq!(product.divide_exact(&b, &run).unwrap(), a);
    }
    let x = MultivariateIntegerPolynomial::variable(2, LEX, 0).unwrap();
    let y = MultivariateIntegerPolynomial::variable(2, LEX, 1).unwrap();
    assert_eq!(x.divide_exact(&y, &run), Err(PolynomialError::NotDivisible));
    let two_x = x.add(&x).unwrap();
    assert_eq!(
        x.divide_exact(&two_x, &run),
        Err(PolynomialError::NotDivisible)
    );
    assert_eq!(
        two_x.divide_exact(&x, &run).unwrap(),
        MultivariateIntegerPolynomial::constant(2, LEX, integer(2))
    );
    let zero = MultivariateIntegerPolynomial::zero(2, LEX);
    assert_eq!(
        x.divide_exact(&zero, &run),
        Err(PolynomialError::DivisionByZero)
    );
}

#[test]
fn division_by_a_list_keeps_the_identity() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(413);
    for _ in 0..CASES {
        let order = generator.order();
        let f = generator.multivariate_integer(order, 6);
        let divisors = vec![
            generator.multivariate_integer(order, 3),
            generator.multivariate_integer(order, 3),
        ];
        if divisors.iter().any(|d| d.is_zero()) {
            continue;
        }
        let (quotients, remainder) = f.divide_by_list(&divisors, &run).unwrap();
        let mut sum = remainder.clone();
        for (quotient, divisor) in quotients.iter().zip(&divisors) {
            sum = sum.add(&quotient.multiply(divisor, &run).unwrap()).unwrap();
        }
        assert_eq!(sum, f);
    }
}

#[test]
fn orders_degrees_content_and_rings() {
    let _test = verin_test_support::start();
    let run = run();
    let p = MultivariateIntegerPolynomial::new(2, LEX, vec![term(&[0, 3], 6), term(&[1, 0], -4)])
        .unwrap();
    assert_eq!(p.leading_term().unwrap().0.exponents(), [1, 0]);
    let graded = p.with_order(MonomialOrder::GradedReverseLexicographic);
    assert_eq!(graded.leading_term().unwrap().0.exponents(), [0, 3]);
    assert_eq!(graded.with_order(LEX), p);
    assert_eq!(p.total_degree(), Some(3));
    assert_eq!(p.content(&run).unwrap(), integer(2));
    assert_eq!(
        MultivariateIntegerPolynomial::zero(2, LEX).total_degree(),
        None
    );
    assert_eq!(p.add(&graded), Err(PolynomialError::DifferentRings));
    assert_eq!(
        p.evaluate(&[integer(1)], &run),
        Err(PolynomialError::DifferentRings)
    );
    assert_eq!(p.derivative(2, &run), Err(PolynomialError::DifferentRings));
    assert_eq!(MultivariateIntegerPolynomial::variable(2, LEX, 2), None);
    assert!(p.multiply(&p, &expired_run()).is_err());
}

/// A lexicographic polynomial in `count` variables with exponents up to
/// `max_exponent` and coefficients up to `bits` bits.
fn wide(
    generator: &mut Generator,
    count: usize,
    terms: usize,
    max_exponent: u32,
    bits: u32,
) -> MultivariateIntegerPolynomial {
    let terms = (0..terms)
        .map(|_| {
            let mut coefficient = integer(generator.below(19) as i64 - 9);
            if bits > 64 {
                coefficient = coefficient
                    .multiply(
                        &Integer::from_u64(u64::MAX)
                            .multiply(&integer(3), &run())
                            .unwrap(),
                        &run(),
                    )
                    .unwrap();
            } else if bits > 8 {
                coefficient = coefficient.multiply(&integer(1 << 60), &run()).unwrap();
            }
            (generator.monomial(count, max_exponent), coefficient)
        })
        .collect();
    MultivariateIntegerPolynomial::new(count, LEX, terms).unwrap()
}

/// The product computed in graded reverse lexicographic order (which does
/// not pack exponents), read back in lexicographic order.
fn unpacked_product(
    a: &MultivariateIntegerPolynomial,
    b: &MultivariateIntegerPolynomial,
) -> MultivariateIntegerPolynomial {
    let graded = MonomialOrder::GradedReverseLexicographic;
    a.with_order(graded)
        .multiply(&b.with_order(graded), &run())
        .unwrap()
        .with_order(LEX)
}

#[test]
fn packed_products_agree_with_unpacked_ones() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(412);
    // Variable counts across the inline and packing limits; exponents that
    // pack, and ones too wide for 64 bits together; coefficients small,
    // near the `i64` limit (sums leave `i128`), and beyond it.
    for count in [2, 8, 17] {
        for max_exponent in [3, 40_000] {
            for bits in [8, 70] {
                let a = wide(&mut generator, count, 6, max_exponent, bits);
                let b = wide(&mut generator, count, 5, max_exponent, bits);
                assert_eq!(a.multiply(&b, &run).unwrap(), unpacked_product(&a, &b));
            }
        }
    }
}

#[test]
#[ignore = "slow: products large enough for the heap merge"]
fn heap_merged_products_agree_with_unpacked_ones() {
    let run = run();
    let mut generator = Generator::new(413);
    for count in [3, 4] {
        let a = wide(&mut generator, count, 400, 30, 8);
        let b = wide(&mut generator, count, 400, 30, 62);
        assert!(a.terms().len() * b.terms().len() > 1 << 16);
        assert_eq!(a.multiply(&b, &run).unwrap(), unpacked_product(&a, &b));
    }
}

/// `(a + b·x₀ + c·x₁ + d·x₂)^power` in three variables, lexicographic.
fn linear_power(coefficients: [i64; 4], power: u32) -> MultivariateIntegerPolynomial {
    let one = Monomial::new(vec![0, 0, 0]);
    let linear = MultivariateIntegerPolynomial::new(
        3,
        LEX,
        vec![
            (one, integer(coefficients[0])),
            term(&[1, 0, 0], coefficients[1]),
            term(&[0, 1, 0], coefficients[2]),
            term(&[0, 0, 1], coefficients[3]),
        ],
    )
    .unwrap();
    let mut result = linear.clone();
    for _ in 1..power {
        result = result.multiply(&linear, &run_on(1)).unwrap();
    }
    result
}

fn run_on(threads: usize) -> verin_execution::Run {
    verin_execution::Run::new(
        verin_execution::Limits::default(),
        verin_execution::Clock::system(),
        verin_execution::CancelToken::new(),
        verin_execution::EngineMemory::new(),
        threads,
    )
}

#[test]
#[ignore = "slow: products above the parallel threshold on 1, 2, and 4 threads"]
fn large_products_are_identical_on_any_number_of_threads() {
    // 680 terms each: 462,400 term products, above the parallel threshold.
    let p = linear_power([1, 2, -3, 1], 14);
    let q = linear_power([1, -1, 1, 5], 14);
    let mut generator = Generator::new(414);
    let grid = |generator: &mut Generator, width, height, scale| {
        let terms = (0..width)
            .flat_map(|i| (0..height).map(move |j| [i, j]))
            .map(|exponents| {
                let coefficient = (1 + generator.below(7) as i64) * scale;
                term(
                    &exponents,
                    if generator.below(2) == 0 {
                        coefficient
                    } else {
                        -coefficient
                    },
                )
            })
            .collect();
        MultivariateIntegerPolynomial::new(2, LEX, terms).unwrap()
    };
    // Gaps along the leading axis make the full packed range much wider
    // than a grid, while many pairs still contribute to the same term.
    let spaced = |polynomial: MultivariateIntegerPolynomial| {
        MultivariateIntegerPolynomial::new(
            2,
            LEX,
            polynomial
                .terms()
                .iter()
                .map(|(m, c)| {
                    let e = m.exponents();
                    (Monomial::from_slice(&[16_384 * e[0], e[1]]), c.clone())
                })
                .collect(),
        )
        .unwrap()
    };
    let wide = |alternating: bool| {
        let terms = (0..24)
            .flat_map(|x| (0..24).map(move |y| (x, y)))
            .map(|(x, y)| {
                let coefficient = if alternating && y % 2 != 0 {
                    -i64::MAX
                } else {
                    i64::MAX
                };
                term(&[16_384 * x, y], coefficient)
            })
            .collect();
        MultivariateIntegerPolynomial::new(2, LEX, terms).unwrap()
    };
    let cases = [
        (p.clone(), q),
        // Coefficients at the two edges exceed i128 with opposite signs;
        // many intermediate coefficients cancel to zero.
        (wide(false), wide(true)),
        (
            spaced(grid(&mut generator, 25, 23, 1)),
            spaced(grid(&mut generator, 31, 17, 1)),
        ),
        (
            grid(&mut generator, 23, 23, 1),
            grid(&mut generator, 31, 17, 1),
        ),
        (
            grid(&mut generator, 17, 31, 1 << 59),
            grid(&mut generator, 24, 22, 1 << 59),
        ),
    ];
    for (left, right) in cases {
        // Ensure these inputs reach the parallel threshold in product.rs.
        assert!(left.terms().len() * right.terms().len() >= 1 << 18);
        let reference = left.multiply_schoolbook(&right, &run_on(1)).unwrap();
        for threads in [1, 2, 4] {
            assert_eq!(
                left.multiply(&right, &run_on(threads)).unwrap(),
                reference,
                "{threads} threads"
            );
            // Reversing the operands splits the other factor's rows.
            assert_eq!(right.multiply(&left, &run_on(threads)).unwrap(), reference);
        }
    }
    // A product that cancels to almost nothing: p · (-p) + p² = 0.
    let square = p.multiply(&p, &run_on(4)).unwrap();
    let negative = p.multiply(&p.negate(), &run_on(4)).unwrap();
    assert!(square.add(&negative).unwrap().terms().is_empty());
}

#[test]
#[ignore = "slow: exact products of large signed multivariate polynomials"]
fn dense_products_in_a_shared_coordinate_keep_all_coefficients() {
    let run = run_on(1);
    let order = LEX;
    let linear = |n| linear_power([1, 1, -2, 3], n);
    let constant = |c| MultivariateIntegerPolynomial::constant(3, order, integer(c));
    let signed = |n, c| linear(n).multiply(&constant(c), &run).unwrap();
    let a = linear(18)
        .add(&signed(17, -2))
        .unwrap()
        .add(&constant(3))
        .unwrap();
    let b = linear(16)
        .add(&signed(15, 2))
        .unwrap()
        .add(&constant(-4))
        .unwrap();
    // The two degree-33 terms cancel. Build the expected expansion by
    // applying the linear term repeatedly, not by multiplying a and b.
    let expected = [(34, 1), (32, -4), (18, -4), (17, 8), (16, 3), (15, 6)]
        .into_iter()
        .fold(constant(-12), |p, (n, c)| p.add(&signed(n, c)).unwrap());
    assert_eq!(a.multiply(&b, &run).unwrap(), expected);
    // A lower-degree term breaks the shared coordinate while leaving the
    // leading terms and the candidate coordinate unchanged.
    let y = MultivariateIntegerPolynomial::new(3, order, vec![term(&[0, 1, 0], 1)]).unwrap();
    assert_eq!(
        a.add(&y).unwrap().multiply(&b, &run).unwrap(),
        expected.add(&y.multiply(&b, &run).unwrap()).unwrap(),
    );
}

fn powers_match_multiplication(powers: std::ops::Range<u64>) {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(0x76390);
    for power in powers {
        let order = generator.order();
        let a = 1 + generator.below(5) as u32;
        let b = 1 + generator.below(5) as u32;
        let c = 1 + generator.below(5) as u32;
        for y in [0, c] {
            // These have a nonzero anchor. With y=0 there are exponent
            // collisions; with y>0 the three monomials are independent.
            let p = MultivariateIntegerPolynomial::new(
                2,
                order,
                vec![
                    term(&[1, 2], -2),
                    term(&[1 + a, 2], -1),
                    term(&[1 + a + b, 2 + y], 3),
                ],
            )
            .unwrap();
            let mut product = MultivariateIntegerPolynomial::constant(2, order, Integer::ONE);
            for _ in 0..power {
                product = product.multiply_schoolbook(&p, &run).unwrap();
            }
            assert_eq!(p.power(power, &run).unwrap(), product);
        }
    }
}

#[test]
fn powers_match_multiplication_with_and_without_exponent_collisions() {
    powers_match_multiplication(8..10);
}

#[test]
#[ignore = "slow: eight powers up to the eleventh"]
fn higher_powers_match_multiplication_with_and_without_exponent_collisions() {
    powers_match_multiplication(8..12);
}
