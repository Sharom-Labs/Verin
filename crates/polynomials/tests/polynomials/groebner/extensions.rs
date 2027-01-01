//! Bases over number fields and with parameters, cofactors from F4, and
//! bases by way of the Hilbert function: each by F4 alone against Buchberger's algorithm.

use std::time::Duration;

use verin_arithmetic::Rational;
use verin_polynomials::{
    GroebnerAlgorithm, GroebnerCase, IntegerPolynomial, Monomial, MonomialOrder,
    MultivariateIntegerPolynomial, MultivariateRationalPolynomial, ParametricGroebnerBasis,
    PolynomialError,
};
use verin_test_support::start;

use super::f4::{random_system, small};
use super::{parse_all, systems, to_rational};
use crate::support::{Generator, expired_run, integer, modulus, rational, run};

const LEX: MonomialOrder = MonomialOrder::Lexicographic;
const GRADED: MonomialOrder = MonomialOrder::GradedLexicographic;
const REVERSE: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const ORDERS: [MonomialOrder; 3] = [LEX, GRADED, REVERSE];

/// The first prime that F4 takes over the rationals.
const FIRST_PRIME: i64 = 4_294_967_291;

fn defining(coefficients: &[i64]) -> IntegerPolynomial {
    IntegerPolynomial::new(coefficients.iter().map(|&c| integer(c)).collect())
}

fn all_rational(inputs: &[MultivariateIntegerPolynomial]) -> Vec<MultivariateRationalPolynomial> {
    inputs.iter().map(to_rational).collect()
}

/// The basis over a number field, whose generator is the last variable.
fn over_field(
    algorithm: Option<GroebnerAlgorithm>,
    inputs: &[MultivariateIntegerPolynomial],
    defining: &IntegerPolynomial,
) -> Vec<MultivariateRationalPolynomial> {
    MultivariateRationalPolynomial::groebner_basis_over_number_field_by(
        algorithm,
        &all_rational(inputs),
        defining,
        &run(),
    )
    .unwrap()
    .expect("F4 gives the basis")
}

fn assert_field_agrees(
    inputs: &[MultivariateIntegerPolynomial],
    defining: &IntegerPolynomial,
) -> Vec<MultivariateRationalPolynomial> {
    let expected = over_field(Some(GroebnerAlgorithm::Buchberger), inputs, defining);
    let found = over_field(Some(GroebnerAlgorithm::F4), inputs, defining);
    assert_eq!(found, expected, "{inputs:?}");
    assert_eq!(over_field(None, inputs, defining), expected, "{inputs:?}");
    expected
}

fn with_parameters(
    algorithm: Option<GroebnerAlgorithm>,
    inputs: &[MultivariateIntegerPolynomial],
    parameters: usize,
) -> ParametricGroebnerBasis {
    MultivariateIntegerPolynomial::groebner_basis_with_parameters_by(
        algorithm,
        inputs,
        parameters,
        &run(),
    )
    .unwrap()
    .expect("F4 gives the basis")
}

fn assert_parameters_agree(
    inputs: &[MultivariateIntegerPolynomial],
    parameters: usize,
) -> ParametricGroebnerBasis {
    let expected = with_parameters(Some(GroebnerAlgorithm::Buchberger), inputs, parameters);
    let found = with_parameters(Some(GroebnerAlgorithm::F4), inputs, parameters);
    assert_eq!(found, expected, "{inputs:?}");
    assert_eq!(with_parameters(None, inputs, parameters), expected);
    expected
}

#[test]
fn a_basis_over_the_field_of_the_square_root_of_two() {
    let _guard = start();
    // x^2 = z y and x y = 1 give x = z y^2 and y^3 = 1/z = z/2.
    let inputs = parse_all(LEX, 3, &["x^2 - z*y", "x*y - 1"]);
    let basis = assert_field_agrees(&inputs, &defining(&[-2, 0, 1]));
    let half = MultivariateRationalPolynomial::new(
        3,
        LEX,
        vec![
            (Monomial::new(vec![0, 3, 0]), rational(1, 1)),
            (Monomial::new(vec![0, 0, 1]), rational(-1, 2)),
        ],
        &run(),
    )
    .unwrap();
    let first = to_rational(&parse_all(LEX, 3, &["x - z*y^2"])[0]);
    assert_eq!(basis, [first, half]);
}

fn check_field(order: MonomialOrder, field: &[i64]) {
    let inputs = parse_all(order, 3, &["x^2 + z*x*y - 1", "y^2 + x - z"]);
    assert_field_agrees(&inputs, &defining(field));
}

#[test]
fn a_field_whose_polynomial_is_not_monic() {
    let _guard = start();
    check_field(REVERSE, &[-2, 0, 0, 3]);
}

#[test]
#[ignore = "slow: fields of degree 1 to 4 in all orders"]
fn number_fields_of_several_degrees() {
    for order in ORDERS {
        check_field(order, &[-3, 1]);
        for field in FIELDS {
            check_field(order, field);
        }
    }
}

#[test]
fn powers_of_the_generator_are_reduced() {
    let _guard = start();
    // z^4 = 4, so the second polynomial is 0 and the first one 2 x - 4.
    let inputs = parse_all(LEX, 2, &["y^2*x - y^4", "y^4*x - 4*x"]);
    let basis = assert_field_agrees(&inputs, &defining(&[-2, 0, 1]));
    assert_eq!(basis, all_rational(&parse_all(LEX, 2, &["x - 2"])));
    // A nonzero element of the field generates everything.
    let inputs = parse_all(LEX, 2, &["x^2 - y", "y + 1"]);
    let basis = assert_field_agrees(&inputs, &defining(&[-2, 0, 1]));
    assert_eq!(basis, all_rational(&parse_all(LEX, 2, &["1"])));
}

#[test]
fn a_bad_prime_is_found_out_over_a_number_field() {
    let _guard = start();
    let text = format!("x^2 + x + {}*y", FIRST_PRIME - 1);
    let inputs = parse_all(LEX, 3, &["x^2 - y", &text]);
    let basis = assert_field_agrees(&inputs, &defining(&[1, 0, 1]));
    assert_eq!(basis.iter().map(|g| g.terms().len()).sum::<usize>(), 4);
}

#[test]
fn what_defines_no_number_field_is_refused() {
    let _guard = start();
    let inputs = all_rational(&parse_all(LEX, 2, &["x - y"]));
    for coefficients in [&[-1, 0, 1][..], &[1, 2, 1], &[5], &[]] {
        let result = MultivariateRationalPolynomial::groebner_basis_over_number_field(
            &inputs,
            &defining(coefficients),
            &run(),
        );
        assert_eq!(result, Err(PolynomialError::NotInvertible));
    }
}

#[test]
fn a_basis_with_two_parameters() {
    let _guard = start();
    // x^2 = z and x y = w give w x = z y and z y^2 = w^2.
    let inputs = parse_all(LEX, 4, &["x^2 - z", "x*y - w"]);
    let result = with_parameters(None, &inputs, 2);
    let expected = parse_all(LEX, 4, &["w*x - z*y", "z*y^2 - w^2"]);
    assert_eq!(result.basis, expected);
    // The parameters alone are x and y here.
    let leading = parse_all(LEX, 2, &["y", "x"]);
    assert_eq!(result.leading_coefficients, leading);
    let at = |z, w| {
        let values = [rational(z, 1), rational(w, 1)];
        result.holds_at(&inputs, &values, &run()).unwrap()
    };
    assert!(at(4, 2) && at(-1, 3));
    // y = 0 and x = ±1 are lost for w = 0.
    assert!(!at(1, 0));
}

#[test]
fn leading_coefficients_that_are_polynomials_in_the_parameters() {
    let _guard = start();
    let inputs = parse_all(REVERSE, 4, &["z*x^2 + x*y + w", "x*y + w*y^2 + 1"]);
    let result = with_parameters(None, &inputs, 2);
    let expected = parse_all(
        REVERSE,
        4,
        &[
            "z*w^2*y^3 - w*y^3 + z*w*y + w*y - y - z*x",
            "z*x^2 - w*y^2 + w - 1",
            "x*y + w*y^2 + 1",
        ],
    );
    assert_eq!(result.basis, expected);
    let leading = parse_all(REVERSE, 2, &["x*y^2 - y", "x"]);
    assert_eq!(result.leading_coefficients, leading);
}

#[test]
fn the_basis_can_be_larger_than_the_ideal_at_a_special_point() {
    let _guard = start();
    // y x = y says x = 1, but nothing for y = 0. The leading coefficient 1
    // does not tell.
    let inputs = parse_all(LEX, 2, &["y*x - y"]);
    let result = assert_parameters_agree(&inputs, 1);
    assert_eq!(result.basis, parse_all(LEX, 2, &["x - 1"]));
    assert!(result.leading_coefficients.is_empty());
    let at = |z| result.holds_at(&inputs, &[rational(z, 1)], &run()).unwrap();
    assert!(at(3) && !at(0));
    let wrong = result.holds_at(&inputs, &[], &run());
    assert_eq!(wrong, Err(PolynomialError::DifferentRings));
}

#[test]
fn cases_for_all_values_of_the_parameters() {
    let _guard = start();
    let cases = |inputs: &[MultivariateIntegerPolynomial]| {
        MultivariateIntegerPolynomial::groebner_basis_cases(inputs, 2, &run()).unwrap()
    };
    // By hand: x^2 = z and x y = w.
    let inputs = parse_all(LEX, 4, &["x^2 - z", "x*y - w"]);
    // The equations, what is not 0 (with x and y for z and w), and the basis.
    let expected: [[&[&str]; 3]; 4] = [
        [&[], &["y", "x"], &["w*x - z*y", "z*y^2 - w^2"]],
        [&["y"], &["x"], &["x^2 - z", "z*y"]],
        [&["x", "y"], &[], &["x^2", "x*y"]],
        [&["x"], &["y", "y^2"], &["1"]],
    ];
    let expected = expected.map(|[equations, nonzero, basis]| GroebnerCase {
        equations: parse_all(LEX, 2, equations),
        nonzero: parse_all(LEX, 2, nonzero),
        basis: parse_all(LEX, 4, basis),
    });
    assert_eq!(cases(&inputs), expected);
}

#[test]
#[ignore = "slow: one case for each of nine points and four systems, and its basis there"]
fn one_case_applies_at_each_point() {
    let cases = |inputs: &[MultivariateIntegerPolynomial]| {
        MultivariateIntegerPolynomial::groebner_basis_cases(inputs, 2, &run()).unwrap()
    };
    for texts in [
        ["x^2 - z", "x*y - w"],
        ["z*x - z", "w*y^2 + z*x"],
        ["z*x^2 + x*y + w", "x*y + w*y + 1"],
        ["z*x + w*y - 1", "w*x + z*y - 1"],
    ] {
        let inputs = parse_all(REVERSE, 4, &texts);
        let cases = cases(&inputs);
        for z in -1..=1 {
            for w in -1..=1 {
                let values = [rational(z, 1), rational(w, 1)];
                let mut here = cases.iter().filter(|case| {
                    let applies = case.applies_at(&values, &run());
                    applies.unwrap()
                });
                let case = here.next().expect("a case for each point");
                assert!(here.next().is_none(), "{texts:?} at {z}, {w}");
                let found = ParametricGroebnerBasis {
                    basis: case.basis.clone(),
                    leading_coefficients: Vec::new(),
                    parameters: 2,
                };
                let inputs = parse_all(LEX, 4, &texts);
                assert!(found.holds_at(&inputs, &values, &run()).unwrap());
            }
        }
    }
}

#[test]
fn cases_of_the_zero_ideal_and_of_a_system_of_conditions() {
    let _guard = start();
    let cases = |texts: &[&str]| {
        let inputs = parse_all(LEX, 3, texts);
        MultivariateIntegerPolynomial::groebner_basis_cases(&inputs, 1, &run()).unwrap()
    };
    let case = |equations: &[&str], nonzero: &[&str], basis: &[&str]| GroebnerCase {
        equations: parse_all(LEX, 1, equations),
        nonzero: parse_all(LEX, 1, nonzero),
        basis: parse_all(LEX, 3, basis),
    };
    assert!(cases(&[]).is_empty());
    assert_eq!(cases(&["0"]), [case(&[], &[], &[])]);
    // Only the parameter z: everything for z != 0, and nothing is asked for 0.
    let expected = [case(&[], &["x"], &["1"]), case(&["x"], &[], &[])];
    assert_eq!(cases(&["z^2", "3*z"]), expected);
    // z x = 1 has no solution for z = 0, and no condition is left over.
    let expected = [case(&[], &["x"], &["z*x - 1"]), case(&["x"], &[], &["1"])];
    assert_eq!(cases(&["z*x - 1"]), expected);
}

type Parametric = (&'static [&'static str], usize, usize);

/// The polynomials, the number of variables, and how many are parameters.
const PARAMETRIC: [Parametric; 6] = [
    // No parameter at all.
    (&["x^2 + y", "x*y - 3"], 2, 0),
    // All are parameters: the ideal is everything or nothing.
    (&["x*y - 1"], 2, 2),
    (&["x^2 + z*y + 1", "y^2 + w*x + z"], 4, 2),
    (&["x^2 - z", "x*y - w"], 4, 2),
    (&["z*x^2 + x*y + w", "x*y + w*y^2 + 1"], 4, 2),
    // Three parameters, and a multiple of the first polynomial.
    (&["y*x^2 - z*x + w^2", "y*x^3 + w^2*x - z*x^2"], 4, 3),
];

#[test]
fn none_and_only_parameters() {
    let _guard = start();
    for (texts, count, parameters) in &PARAMETRIC[..2] {
        assert_parameters_agree(&parse_all(REVERSE, *count, texts), *parameters);
    }
}

#[test]
#[ignore = "slow: up to three parameters in all orders"]
fn parameters_in_all_orders() {
    for order in ORDERS {
        for (texts, count, parameters) in PARAMETRIC {
            assert_parameters_agree(&parse_all(order, count, texts), parameters);
        }
    }
}

#[test]
fn a_bad_prime_is_found_out_with_parameters() {
    let _guard = start();
    let text = format!("x^2 + z*x + {}*y", FIRST_PRIME - 1);
    let inputs = parse_all(LEX, 3, &["x^2 - y", &text]);
    assert_parameters_agree(&inputs, 1);
}

#[test]
fn too_many_parameters_are_refused() {
    let _guard = start();
    let inputs = parse_all(LEX, 2, &["x - y"]);
    let result = MultivariateIntegerPolynomial::groebner_basis_with_parameters(&inputs, 3, &run());
    assert_eq!(result, Err(PolynomialError::DifferentRings));
}

/// Irreducible, of several degrees and with leading coefficients that are
/// not 1.
const FIELDS: [&[i64]; 6] = [
    &[1, 0, 1],
    &[-2, 0, 1],
    &[1, 1, 1],
    &[-2, 0, 0, 3],
    &[5, -4, 0, 2],
    &[1, 1, 1, 1, 1],
];

/// Random systems whose last variable is the generator of a number field, or
/// whose last ones are parameters: F4 alone, Buchberger's algorithm alone,
/// and both in turns give the same. One that takes long is left out.
fn sweep(seed: u64, trials: usize) {
    let mut generator = Generator::new(seed);
    let mut compared = 0;
    let mut add = |results: [Result<String, PolynomialError>; 3], inputs: &dyn std::fmt::Debug| {
        let interrupted = |r: &Result<_, _>| matches!(r, Err(PolynomialError::Interrupted(_)));
        if !results.iter().any(interrupted) {
            assert!(results[0].is_ok(), "{results:?}: {inputs:?}");
            assert_eq!(results[0], results[1], "{inputs:?}");
            assert_eq!(results[0], results[2], "{inputs:?}");
            compared += 1;
        }
    };
    let algorithms = [
        Some(GroebnerAlgorithm::Buchberger),
        Some(GroebnerAlgorithm::F4),
        None,
    ];
    for trial in 0..trials {
        let order = ORDERS[trial % 3];
        let count = 2 + trial / 3 % 3;
        let inputs = random_system(&mut generator, order, count, [3, 3, 3], small);
        let field = defining(FIELDS[trial % FIELDS.len()]);
        let rational = all_rational(&inputs);
        let results = algorithms.map(|algorithm| {
            let run = run().within(Duration::from_secs(2));
            MultivariateRationalPolynomial::groebner_basis_over_number_field_by(
                algorithm, &rational, &field, &run,
            )
            .map(|basis| format!("{:?}", basis.expect("F4 gives the basis")))
        });
        add(results, &(&field, &inputs));
        let parameters = 1 + trial % (count - 1);
        let results = algorithms.map(|algorithm| {
            let run = run().within(Duration::from_secs(2));
            MultivariateIntegerPolynomial::groebner_basis_with_parameters_by(
                algorithm, &inputs, parameters, &run,
            )
            .map(|basis| format!("{:?}", basis.expect("F4 gives the basis")))
        });
        add(results, &(parameters, &inputs));
    }
    assert!(10 * compared > 19 * trials, "{compared} of {}", 2 * trials);
}

#[test]
fn random_systems_over_fields_and_with_parameters() {
    let _guard = start();
    sweep(4411, 2);
}

#[test]
#[ignore = "slow: 900 random systems over number fields, and with parameters"]
fn many_random_systems_over_fields_and_with_parameters() {
    sweep(4412, 900);
}

#[test]
#[ignore = "slow: cofactors of 900 random systems"]
fn cofactors_of_many_random_systems_multiply_back() {
    let mut generator = Generator::new(4413);
    for trial in 0..900 {
        let count = 1 + trial / 3 % 3;
        let order = ORDERS[trial % 3];
        let inputs = random_system(&mut generator, order, count, [3, 3, 2], small);
        check_cofactors(&all_rational(&inputs));
    }
}

/// The basis and its cofactors by F4 alone; the cofactors multiply back.
fn check_cofactors(inputs: &[MultivariateRationalPolynomial]) {
    let run = run();
    let result = MultivariateRationalPolynomial::groebner_basis_with_cofactors_by(
        Some(GroebnerAlgorithm::F4),
        inputs,
        &run,
    )
    .unwrap()
    .expect("F4 gives the cofactors");
    let basis = MultivariateRationalPolynomial::groebner_basis(inputs, &run).unwrap();
    assert_eq!(result.basis, basis);
    assert_eq!(result.cofactors.len(), basis.len());
    for (element, cofactors) in basis.iter().zip(&result.cofactors) {
        assert_eq!(cofactors.len(), inputs.len());
        let mut total =
            MultivariateRationalPolynomial::zero(element.variable_count(), element.order());
        for (cofactor, input) in cofactors.iter().zip(inputs) {
            let product = cofactor.multiply(input, &run).unwrap();
            total = total.add(&product, &run).unwrap();
        }
        assert_eq!(&total, element);
    }
}

/// Inputs with zeros, repetitions, fractions, and constants.
fn check_awkward_cofactors(order: MonomialOrder) {
    // With a last step to the reduced basis, a zero, a polynomial twice,
    // and an input that is no integer polynomial.
    let mut inputs = all_rational(&parse_all(
        order,
        3,
        &["x^2 + y*z - 2", "0", "3*x*y - z", "3*x*y - z", "y^2 + 5*x"],
    ));
    let scale = rational(-2, 7);
    inputs[0] = inputs[0]
        .multiply_by_term(&Monomial::one(3), &scale, &run())
        .unwrap();
    check_cofactors(&inputs);
    // The whole ring, found and given.
    check_cofactors(&all_rational(&parse_all(
        order,
        2,
        &["x*y + 1", "x", "y - 3"],
    )));
    check_cofactors(&all_rational(&parse_all(order, 2, &["x*y + 1", "-4"])));
}

#[test]
fn cofactors_from_a_second_replay() {
    let _guard = start();
    check_awkward_cofactors(REVERSE);
}

#[test]
#[ignore = "slow: cofactors in all orders, and of a larger system"]
fn cofactors_in_all_orders() {
    for order in ORDERS {
        check_awkward_cofactors(order);
        check_cofactors(&all_rational(&systems::cyclic(4, order)));
    }
}

fn by(
    algorithm: GroebnerAlgorithm,
    inputs: &[MultivariateIntegerPolynomial],
    prime: Option<u64>,
) -> Vec<MultivariateIntegerPolynomial> {
    let prime = prime.map(modulus);
    MultivariateIntegerPolynomial::groebner_basis_by(algorithm, inputs, prime, &run())
        .unwrap()
        .expect("a basis")
}

fn check_hilbert(inputs: &[MultivariateIntegerPolynomial], primes: &[Option<u64>]) {
    for &prime in primes {
        let expected = by(GroebnerAlgorithm::Buchberger, inputs, prime);
        let found = by(GroebnerAlgorithm::Hilbert, inputs, prime);
        assert_eq!(found, expected, "{prime:?}: {inputs:?}");
    }
}

#[test]
fn the_hilbert_function_gives_the_same_basis() {
    let _guard = start();
    check_hilbert(
        &parse_all(LEX, 3, &["x*y - z", "x*z - y", "y^2*z - x"]),
        &[Some(101)],
    );
    check_hilbert(&parse_all(GRADED, 2, &["x^2*y + x", "x*y^2"]), &[None]);
    // The whole ring.
    let one = ["x*y + y", "x*y + y", "0", "x*y + y + 1"];
    check_hilbert(&parse_all(GRADED, 2, &one), &[Some(101)]);
}

#[test]
#[ignore = "slow: bases by way of the Hilbert function in all orders"]
fn the_hilbert_function_gives_larger_bases() {
    for order in ORDERS {
        let small = parse_all(order, 3, &["x*y - z", "x*z - y", "y^2*z - x"]);
        let [cyclic, katsura, eco] = [
            systems::cyclic(4, order),
            systems::katsura(3, order),
            systems::eco(5, order),
        ];
        for inputs in [small, cyclic, katsura, eco] {
            check_hilbert(&inputs, &[None, Some(101)]);
        }
    }
}

#[test]
fn an_interrupt_stops_each_of_them() {
    let _guard = start();
    let run = expired_run();
    let inputs = systems::cyclic(4, REVERSE);
    let f4 = Some(GroebnerAlgorithm::F4);
    let interrupted = |error| matches!(error, Some(PolynomialError::Interrupted(_)));
    let rationals: Vec<MultivariateRationalPolynomial> = all_rational(&inputs);
    let field = MultivariateRationalPolynomial::groebner_basis_over_number_field_by(
        f4,
        &rationals,
        &defining(&[1, 0, 1]),
        &run,
    );
    assert!(interrupted(field.err()));
    let parameters =
        MultivariateIntegerPolynomial::groebner_basis_with_parameters_by(f4, &inputs, 1, &run);
    assert!(interrupted(parameters.err()));
    let cofactors =
        MultivariateRationalPolynomial::groebner_basis_with_cofactors_by(f4, &rationals, &run);
    assert!(interrupted(cofactors.err()));
}

#[test]
#[ignore = "slow: larger systems over fields of degree 4 and with two parameters"]
fn larger_systems_by_f4_keep_their_values() {
    // w is a fifth root of unity.
    let run = run();
    let fifth = defining(&[1, 1, 1, 1, 1]);
    let inputs = parse_all(
        REVERSE,
        4,
        &["x^3 + w*y^2*z - 2", "y^3 + w^2*x*z + x", "z^3 - w*x*y + 1"],
    );
    let basis = over_field(Some(GroebnerAlgorithm::F4), &inputs, &fifth);
    assert_eq!(
        basis,
        over_field(Some(GroebnerAlgorithm::Buchberger), &inputs, &fifth)
    );
    let inputs = parse_all(REVERSE, 4, &["x^3 + z*y^2 + w", "y^3 + w*x*y + z*x + 1"]);
    let result = assert_parameters_agree(&inputs, 2);
    let values = [rational(3, 2), Rational::ONE];
    assert!(result.holds_at(&inputs, &values, &run).unwrap());
}
