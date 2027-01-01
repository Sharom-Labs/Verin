//! F4 alone against Buchberger's algorithm alone, and the public operations
//! against both: the reduced basis is unique, so all have to agree.

use std::time::Duration;

use verin_arithmetic::Integer;
use verin_execution::{CancelToken, Clock, EngineMemory, Limits, Run};
use verin_number_theory::Modulus;
use verin_polynomials::{
    GroebnerAlgorithm, Monomial, MonomialOrder, MultivariateIntegerPolynomial,
    MultivariateRationalPolynomial, PolynomialError,
};
use verin_test_support::start;

use super::{parse_all, systems, to_rational};
use crate::support::{Generator, LARGE_PRIME, expired_run, integer, modulus, run};

const LEX: MonomialOrder = MonomialOrder::Lexicographic;
const GRADED: MonomialOrder = MonomialOrder::GradedLexicographic;
const REVERSE: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const ORDERS: [MonomialOrder; 3] = [LEX, GRADED, REVERSE];

/// Small ones, and both sides of `2^32`, where the arithmetic changes.
const PRIMES: [u64; 7] = [
    2,
    3,
    101,
    2_147_483_647,
    4_294_967_291,
    4_294_967_311,
    LARGE_PRIME,
];

/// The first prime that F4 takes over the rationals.
const FIRST_PRIME: i64 = 4_294_967_291;

type Polynomials = Vec<MultivariateIntegerPolynomial>;

fn by(
    algorithm: GroebnerAlgorithm,
    inputs: &[MultivariateIntegerPolynomial],
    modulus: Option<Modulus>,
    run: &Run,
) -> Result<Option<Polynomials>, PolynomialError> {
    MultivariateIntegerPolynomial::groebner_basis_by(algorithm, inputs, modulus, run)
}

fn f4(inputs: &[MultivariateIntegerPolynomial], modulus: Option<Modulus>) -> Polynomials {
    by(GroebnerAlgorithm::F4, inputs, modulus, &run())
        .unwrap()
        .expect("F4 gives the basis")
}

fn buchberger(inputs: &[MultivariateIntegerPolynomial], modulus: Option<Modulus>) -> Polynomials {
    by(GroebnerAlgorithm::Buchberger, inputs, modulus, &run())
        .unwrap()
        .unwrap()
}

/// What the public operations give.
fn public(inputs: &[MultivariateIntegerPolynomial], modulus: Option<Modulus>) -> Polynomials {
    match modulus {
        None => MultivariateIntegerPolynomial::groebner_basis(inputs, &run()),
        Some(p) => MultivariateIntegerPolynomial::groebner_basis_modulo(inputs, p, &run()),
    }
    .unwrap()
}

fn assert_all_agree(inputs: &[MultivariateIntegerPolynomial], modulus: Option<Modulus>) {
    let expected = buchberger(inputs, modulus);
    assert_eq!(f4(inputs, modulus), expected, "{modulus:?}: {inputs:?}");
    assert_eq!(public(inputs, modulus), expected, "{modulus:?}: {inputs:?}");
}

/// Up to `polynomials` polynomials with up to `terms` terms of total degree
/// at most `degree`, and coefficients from `coefficient`.
pub(super) fn random_system(
    generator: &mut Generator,
    order: MonomialOrder,
    count: usize,
    [polynomials, terms, degree]: [u64; 3],
    coefficient: impl Fn(&mut Generator) -> Integer,
) -> Polynomials {
    (0..1 + generator.below(polynomials))
        .map(|_| {
            let terms = (0..1 + generator.below(terms))
                .map(|_| {
                    let mut exponents = vec![0; count];
                    for _ in 0..generator.below(degree + 1) {
                        exponents[generator.below(count as u64) as usize] += 1;
                    }
                    (Monomial::new(exponents), coefficient(generator))
                })
                .collect();
            MultivariateIntegerPolynomial::new(count, order, terms).unwrap()
        })
        .collect()
}

pub(super) fn small(generator: &mut Generator) -> Integer {
    integer(generator.below(19) as i64 - 9)
}

#[test]
fn random_systems_modulo_primes() {
    let _guard = start();
    let mut generator = Generator::new(4401);
    for (index, prime) in PRIMES.into_iter().enumerate() {
        let order = ORDERS[index % 3];
        let inputs = random_system(&mut generator, order, 3, [3, 3, 2], |generator| {
            Integer::from_u64(generator.next_u64())
        });
        assert_all_agree(&inputs, Some(modulus(prime)));
    }
}

#[test]
fn random_systems_over_the_rationals() {
    let _guard = start();
    let mut generator = Generator::new(4402);
    for order in ORDERS {
        let inputs = random_system(&mut generator, order, 3, [3, 3, 2], small);
        assert_all_agree(&inputs, None);
    }
}

/// Compare on many random systems. Buchberger's algorithm takes very long
/// for a few of them: those are left out, but there must not be many.
fn sweep(seed: u64, trials: usize, next: impl Fn(&mut Generator, usize) -> (Polynomials, u64)) {
    let mut generator = Generator::new(seed);
    let mut compared = 0;
    for trial in 0..trials {
        let (inputs, prime) = next(&mut generator, trial);
        let prime = Modulus::new(prime);
        let limited = run().within(Duration::from_secs(2));
        match by(GroebnerAlgorithm::Buchberger, &inputs, prime, &limited) {
            Ok(expected) => {
                let expected = expected.unwrap();
                assert_eq!(f4(&inputs, prime), expected, "{prime:?}: {inputs:?}");
                assert_eq!(public(&inputs, prime), expected, "{prime:?}: {inputs:?}");
                compared += 1;
            }
            Err(PolynomialError::Interrupted(_)) => {}
            Err(error) => panic!("{error}"),
        }
    }
    assert!(20 * compared > 19 * trials, "{compared} of {trials}");
}

#[test]
#[ignore = "slow: 3,000 random systems modulo primes of all sizes"]
fn many_random_systems_modulo_primes() {
    sweep(4403, 3000, |generator, trial| {
        let order = ORDERS[trial / PRIMES.len() % 3];
        let count = 1 + trial % 4;
        let inputs = random_system(generator, order, count, [4, 4, 3], |generator| {
            Integer::from_u64(generator.next_u64())
        });
        (inputs, PRIMES[trial % PRIMES.len()])
    });
}

#[test]
#[ignore = "slow: 1,500 random systems over the rationals, some with long coefficients"]
fn many_random_systems_over_the_rationals() {
    sweep(4404, 1500, |generator, trial| {
        let order = ORDERS[trial % 3];
        let count = 1 + trial / 3 % 4;
        let inputs = if trial % 10 == 0 {
            random_system(generator, order, count, [3, 3, 2], |g| g.coefficient(4))
        } else {
            random_system(generator, order, count, [4, 4, 3], small)
        };
        // No modulus.
        (inputs, 0)
    });
}

#[test]
#[ignore = "slow: the change of order against F4 on 300 systems with finitely many zeros"]
fn a_change_of_order_gives_the_basis_of_f4() {
    let mut generator = Generator::new(4406);
    for trial in 0..300 {
        // A pure power of each variable, so the lexicographic basis comes from
        // the graded one.
        let count = 4 + trial % 2;
        let mut inputs = random_system(&mut generator, LEX, count, [2, 3, 2], small);
        for index in 0..count {
            let mut exponents = vec![0; count];
            exponents[index] = 2 + (index == trial % count) as u32;
            let power = (Monomial::new(exponents), integer(1));
            let lower = random_system(&mut generator, LEX, count, [1, 3, 1], small);
            let terms = lower[0].terms().iter().cloned().chain([power]).collect();
            inputs.push(MultivariateIntegerPolynomial::new(count, LEX, terms).unwrap());
        }
        assert_eq!(public(&inputs, None), f4(&inputs, None), "{inputs:?}");
    }
}

/// Large enough that both algorithms get their turns.
#[test]
#[ignore = "slow: systems that take longer than the head start"]
fn turns_give_the_basis_of_each_algorithm() {
    for inputs in [
        systems::katsura(5, GRADED),
        systems::eco(7, REVERSE),
        systems::noon(5, REVERSE),
        systems::cyclic(6, REVERSE),
    ] {
        for p in [None, Some(modulus(32_003)), Some(modulus(LARGE_PRIME))] {
            assert_all_agree(&inputs, p);
        }
    }
}

#[test]
fn small_classical_systems() {
    let _guard = start();
    let cyclic = systems::cyclic(4, REVERSE);
    assert_all_agree(&cyclic, Some(modulus(32_003)));
    assert_all_agree(&cyclic, None);
}

#[test]
#[ignore = "slow: classical systems in all orders, modulo a prime and over the rationals"]
fn classical_systems_in_all_orders() {
    for order in ORDERS {
        for inputs in [
            systems::katsura(3, order),
            systems::cyclic(4, order),
            systems::eco(5, order),
            systems::noon(3, order),
        ] {
            for p in [None, Some(modulus(32_003)), Some(modulus(LARGE_PRIME))] {
                assert_all_agree(&inputs, p);
            }
        }
    }
}

#[test]
#[ignore = "slow: larger classical systems in graded orders"]
fn larger_classical_systems_have_bases_of_known_size() {
    let prime = Some(modulus(1_073_741_827));
    for (inputs, size) in [
        (systems::katsura(4, REVERSE), 13),
        (systems::cyclic(5, REVERSE), 20),
    ] {
        assert_eq!(f4(&inputs, prime).len(), size);
        assert_eq!(f4(&inputs, None).len(), size);
        assert_all_agree(&inputs, prime);
    }
    for inputs in [
        systems::katsura(5, GRADED),
        systems::eco(6, GRADED),
        systems::noon(4, GRADED),
    ] {
        let basis = f4(&inputs, None);
        assert_eq!(public(&inputs, None), basis);
        // At a good prime the images of the ideal and of its basis have the
        // same basis.
        assert_eq!(f4(&basis, prime), f4(&inputs, prime));
    }
}

/// `x^2 - y` and `x + p y`, the second one with the first added. Modulo `p`
/// one of the two solutions is lost: the basis is `x, y`.
fn deceptive(order: MonomialOrder) -> Polynomials {
    let text = format!("x^2 + x + {}*y", FIRST_PRIME - 1);
    parse_all(order, 2, &["x^2 - y", &text])
}

#[test]
fn a_prime_that_loses_a_solution_is_found_out() {
    let _guard = start();
    for order in ORDERS {
        let inputs = deceptive(order);
        let image = f4(&inputs, Some(modulus(FIRST_PRIME as u64)));
        assert_eq!(image, parse_all(order, 2, &["x", "y"]));
        let basis = f4(&inputs, None);
        assert_eq!(basis, buchberger(&inputs, None));
        assert_eq!(basis.iter().map(|g| g.terms().len()).sum::<usize>(), 4);
    }
}

#[test]
fn a_prime_that_divides_a_coefficient_is_left_out() {
    let _guard = start();
    let text = format!("{FIRST_PRIME}*x^2 + y");
    for order in ORDERS {
        let inputs = parse_all(order, 2, &[&text, "x*y - 1"]);
        assert_all_agree(&inputs, None);
    }
}

#[test]
fn degenerate_ideals() {
    let _guard = start();
    for p in [None, Some(modulus(2)), Some(modulus(LARGE_PRIME))] {
        let parse = |texts: &[&str]| parse_all(REVERSE, 2, texts);
        let zero = MultivariateIntegerPolynomial::zero(2, REVERSE);
        assert_eq!(f4(&[], p), []);
        assert_eq!(f4(&[zero.clone(), zero.clone()], p), []);
        let itself = parse(&["x*y + y"]);
        assert_eq!(f4(&itself, p), itself);
        let repeated = [itself[0].clone(), zero, itself[0].clone()];
        assert_eq!(f4(&repeated, p), itself);
        // A constant, given and found.
        let one = parse(&["1"]);
        assert_eq!(f4(&parse(&["x*y + y", "1"]), p), one);
        assert_eq!(f4(&parse(&["x*y + y", "x*y + y + 1"]), p), one);
    }
    // The greatest common divisor in one variable.
    let inputs = parse_all(LEX, 1, &["x^3 + 2*x^2 + x", "x^2 + 3*x + 2"]);
    assert_eq!(f4(&inputs, None), parse_all(LEX, 1, &["x + 1"]));
}

#[test]
fn exponents_at_the_limits_of_the_packed_fields() {
    let _guard = start();
    // The S-polynomial has z^(e + 1).
    let inputs = |order, e: u32| {
        let text = format!("x^{e}*y + 5*z^{e}");
        parse_all(order, 3, &[&text, "y*z + 7"])
    };
    for limit in [1 << 7, 1 << 15] {
        for e in [limit - 2, limit - 1, limit] {
            for order in ORDERS {
                assert_all_agree(&inputs(order, e), Some(modulus(101)));
            }
        }
    }
    // Beyond the widest field F4 gives up, and the operation goes on. In this
    // order Buchberger's algorithm meets no degree of 2^32.
    let inputs = inputs(LEX, (1 << 31) - 1);
    let p = modulus(101);
    let none = by(GroebnerAlgorithm::F4, &inputs, Some(p), &run());
    assert_eq!(none, Ok(None));
    assert_eq!(public(&inputs, Some(p)), buchberger(&inputs, Some(p)));
}

#[test]
fn a_composite_modulus_without_an_inverse_is_an_error() {
    let _guard = start();
    let inputs = parse_all(LEX, 2, &["2*x + 1", "y"]);
    for algorithm in [GroebnerAlgorithm::Buchberger, GroebnerAlgorithm::F4] {
        assert_eq!(
            by(algorithm, &inputs, Some(modulus(6)), &run()),
            Err(PolynomialError::NotInvertible)
        );
    }
}

#[test]
fn the_basis_with_cofactors_is_the_same() {
    let _guard = start();
    let run = run();
    let inputs = systems::katsura(2, GRADED);
    let rational: Vec<_> = inputs.iter().map(to_rational).collect();
    let cofactors =
        MultivariateRationalPolynomial::groebner_basis_with_cofactors(&rational, &run).unwrap();
    let basis: Vec<_> = f4(&inputs, None)
        .iter()
        .map(|g| {
            let g = to_rational(g);
            let scale = g.leading_term().unwrap().1.reciprocal().unwrap();
            g.multiply_by_term(&Monomial::one(3), &scale, &run).unwrap()
        })
        .collect();
    assert_eq!(cofactors.basis, basis);
}

#[test]
fn an_interrupt_stops_it() {
    let _guard = start();
    let cancel = CancelToken::new();
    cancel.cancel();
    let cancelled = Run::new(
        Limits::default(),
        Clock::system(),
        cancel,
        EngineMemory::new(),
        1,
    );
    let inputs = systems::cyclic(4, GRADED);
    for run in [expired_run(), cancelled] {
        for p in [None, Some(modulus(101))] {
            let result = by(GroebnerAlgorithm::F4, &inputs, p, &run);
            assert!(matches!(result, Err(PolynomialError::Interrupted(_))));
        }
    }
}

#[test]
#[ignore = "slow: interrupts at many points of one computation"]
fn an_interrupt_at_any_point_gives_an_error_or_the_basis() {
    let inputs = systems::katsura(5, GRADED);
    let expected = f4(&inputs, None);
    let mut interrupted = 0;
    let mut limit = Duration::from_micros(50);
    loop {
        let run = run().within(limit);
        match MultivariateIntegerPolynomial::groebner_basis(&inputs, &run) {
            Ok(basis) => {
                assert_eq!(basis, expected);
                break;
            }
            Err(PolynomialError::Interrupted(_)) => interrupted += 1,
            Err(error) => panic!("{error}"),
        }
        limit += limit / 3;
    }
    assert!(interrupted > 3, "{interrupted}");
}

#[test]
#[ignore = "slow: long coefficients, for which Buchberger's algorithm is far faster"]
fn long_coefficients_do_not_wait_for_f4() {
    // Three dense quadrics with coefficients of 1,300 bits, whose basis needs
    // thousands of primes.
    let mut generator = Generator::new(4405);
    let monomials: [[u32; 3]; 7] = [
        [2, 0, 0],
        [1, 1, 0],
        [0, 2, 0],
        [0, 1, 1],
        [0, 0, 2],
        [0, 0, 1],
        [0, 0, 0],
    ];
    let inputs: Polynomials = (0..3)
        .map(|_| {
            let terms = monomials
                .iter()
                .map(|exponents| {
                    let limbs = (0..20).map(|_| generator.next_u64() | 1).collect();
                    let coefficient = Integer::from_sign_and_limbs(false, limbs);
                    (Monomial::new(exponents.to_vec()), coefficient)
                })
                .collect();
            MultivariateIntegerPolynomial::new(3, REVERSE, terms).unwrap()
        })
        .collect();
    let clock = Clock::system();
    let expected = buchberger(&inputs, None);
    let alone = clock.elapsed();
    let clock = Clock::system();
    assert_eq!(public(&inputs, None), expected);
    // The turns of F4 cost about as much again. The rest is for the
    // estimates of work and for a busy machine.
    assert!(clock.elapsed() < 10 * alone + Duration::from_millis(100));
}
