//! Properties of every reduced basis, on random small ideals: inputs and
//! random combinations of them reduce to zero, S-polynomials reduce to zero
//! (Buchberger's criterion), the basis is reduced, permuting the inputs
//! changes nothing, and the cofactors multiply back.

use cedar_polynomials::{
    Monomial, MonomialOrder, MultivariateIntegerPolynomial, MultivariateRationalPolynomial,
};
use cedar_test_support::start;

use super::to_rational;
use crate::support::{Generator, run};

const CASES: usize = 4;

fn random_ideal(generator: &mut Generator) -> (MonomialOrder, Vec<MultivariateIntegerPolynomial>) {
    let order = match generator.below(3) {
        0 => MonomialOrder::Lexicographic,
        1 => MonomialOrder::GradedLexicographic,
        _ => MonomialOrder::GradedReverseLexicographic,
    };
    let count = 2 + generator.below(2) as usize;
    let inputs = (0..count)
        .map(|_| {
            let terms = (0..1 + generator.below(3))
                .map(|_| {
                    (
                        Monomial::new((0..3).map(|_| generator.below(3) as u32).collect()),
                        crate::support::integer(generator.below(9) as i64 - 4),
                    )
                })
                .collect();
            MultivariateIntegerPolynomial::new(3, order, terms).unwrap()
        })
        .collect();
    (order, inputs)
}

fn rational_basis(inputs: &[MultivariateIntegerPolynomial]) -> Vec<MultivariateRationalPolynomial> {
    let inputs: Vec<_> = inputs.iter().map(to_rational).collect();
    MultivariateRationalPolynomial::groebner_basis(&inputs, &run()).unwrap()
}

fn reduces_to_zero(
    p: &MultivariateRationalPolynomial,
    basis: &[MultivariateRationalPolynomial],
) -> bool {
    p.reduce(basis, &run()).unwrap().1.is_zero()
}

#[test]
fn inputs_and_combinations_reduce_to_zero() {
    let _guard = start();
    let run = run();
    let mut generator = Generator::new(9301);
    for _ in 0..CASES {
        let (order, inputs) = random_ideal(&mut generator);
        let basis = rational_basis(&inputs);
        let mut combination = MultivariateRationalPolynomial::zero(3, order);
        for input in &inputs {
            let input = to_rational(input);
            assert!(reduces_to_zero(&input, &basis));
            let multiplier = to_rational(&generator.multivariate_integer(order, 2));
            combination = combination
                .add(&multiplier.multiply(&input, &run).unwrap(), &run)
                .unwrap();
        }
        assert!(reduces_to_zero(&combination, &basis));
    }
}

#[test]
fn basis_is_reduced_and_closed_under_s_polynomials() {
    let _guard = start();
    let run = run();
    let mut generator = Generator::new(9302);
    for _ in 0..CASES {
        let (_, inputs) = random_ideal(&mut generator);
        let basis = rational_basis(&inputs);
        for (i, g) in basis.iter().enumerate() {
            let (leading, coefficient) = g.leading_term().unwrap();
            assert!(
                coefficient.is_integer()
                    && coefficient.numerator() == &cedar_arithmetic::Integer::ONE
            );
            for (j, other) in basis.iter().enumerate() {
                if i == j {
                    continue;
                }
                let other_leading = &other.leading_term().unwrap().0;
                assert!(g.terms().iter().all(|(m, _)| !other_leading.divides(m)));
                // S(g, other) reduces to zero.
                let lcm = Monomial::new(
                    leading
                        .exponents()
                        .iter()
                        .zip(other_leading.exponents())
                        .map(|(a, b)| *a.max(b))
                        .collect(),
                );
                let one = cedar_arithmetic::Rational::ONE;
                let left = g
                    .multiply_by_term(&lcm.divide(leading).unwrap(), &one, &run)
                    .unwrap();
                let right = other
                    .multiply_by_term(&lcm.divide(other_leading).unwrap(), &one, &run)
                    .unwrap();
                assert!(reduces_to_zero(
                    &left.subtract(&right, &run).unwrap(),
                    &basis
                ));
            }
        }
    }
}

#[test]
fn permuted_inputs_give_the_same_basis() {
    let _guard = start();
    let mut generator = Generator::new(9303);
    for _ in 0..CASES {
        let (_, inputs) = random_ideal(&mut generator);
        let mut reversed = inputs.clone();
        reversed.reverse();
        let basis = MultivariateIntegerPolynomial::groebner_basis(&inputs, &run()).unwrap();
        assert_eq!(
            MultivariateIntegerPolynomial::groebner_basis(&reversed, &run()).unwrap(),
            basis
        );
        // Over the rationals: the same elements, made monic.
        let rational = rational_basis(&inputs);
        assert_eq!(rational.len(), basis.len());
    }
}

#[test]
fn cofactors_multiply_back() {
    let _guard = start();
    let run = run();
    let mut generator = Generator::new(9304);
    for _ in 0..CASES {
        let (order, inputs) = random_ideal(&mut generator);
        let rational: Vec<_> = inputs.iter().map(to_rational).collect();
        let result =
            MultivariateRationalPolynomial::groebner_basis_with_cofactors(&rational, &run).unwrap();
        assert_eq!(result.basis, rational_basis(&inputs));
        for (element, cofactors) in result.basis.iter().zip(&result.cofactors) {
            let mut total = MultivariateRationalPolynomial::zero(3, order);
            for (cofactor, input) in cofactors.iter().zip(&rational) {
                total = total
                    .add(&cofactor.multiply(input, &run).unwrap(), &run)
                    .unwrap();
            }
            assert_eq!(&total, element);
        }
    }
}
