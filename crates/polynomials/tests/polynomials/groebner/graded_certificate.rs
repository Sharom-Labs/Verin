//! Cross-check the complete graded basis over Q, and that of F4 alone, with a
//! small, unoptimized reference. It uses neither modular images nor pair criteria and performs
//! its own ordinary multivariate division, including final interreduction.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;
use verin_number_theory::Modulus;
use verin_polynomials::{
    GroebnerAlgorithm, Monomial, MonomialOrder, MultivariateIntegerPolynomial,
    MultivariateRationalPolynomial,
};
use verin_test_support::start;

const VARIABLES: usize = 6;
const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
/// The first two primes that F4 takes over the rationals.
const FIRST_PRIME: u64 = 4_294_967_291;
const SECOND_PRIME: u64 = 4_294_967_279;
type Powers = [u32; VARIABLES];
type Poly = BTreeMap<Term, Rational>;

#[derive(Clone, Copy, Eq, PartialEq)]
struct Term(Powers);

impl PartialOrd for Term {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Term {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0
            .iter()
            .sum::<u32>()
            .cmp(&other.0.iter().sum())
            .then_with(|| other.0.iter().rev().cmp(self.0.iter().rev()))
    }
}

fn quotient(a: Term, b: Term) -> Option<Powers> {
    let mut diff = [0; VARIABLES];
    for (i, slot) in diff.iter_mut().enumerate() {
        *slot = a.0[i].checked_sub(b.0[i])?;
    }
    Some(diff)
}

fn subtract_multiple(left: &mut Poly, right: &Poly, shift: Powers, scale: &Rational, run: &Run) {
    for (&Term(powers), coefficient) in right {
        let key = Term(std::array::from_fn(|i| powers[i] + shift[i]));
        let value = scale.multiply(coefficient, run).unwrap();
        let updated = left
            .get(&key)
            .unwrap_or(&Rational::ZERO)
            .subtract(&value, run)
            .unwrap();
        if updated.is_zero() {
            left.remove(&key);
        } else {
            left.insert(key, updated);
        }
    }
}

fn remainder(mut dividend: Poly, divisors: &[&Poly], run: &Run) -> Poly {
    let mut rem = Poly::new();
    while let Some((&term, coefficient)) = dividend.last_key_value() {
        if let Some((divisor, shift, scale)) = divisors.iter().find_map(|&divisor| {
            let (&leading, lc) = divisor.last_key_value().unwrap();
            Some((
                divisor,
                quotient(term, leading)?,
                coefficient.divide(lc, run).unwrap(),
            ))
        }) {
            subtract_multiple(&mut dividend, divisor, shift, &scale, run);
        } else {
            let (term, coefficient) = dividend.pop_last().unwrap();
            rem.insert(term, coefficient);
        }
    }
    rem
}

fn monic(mut p: Poly, run: &Run) -> Poly {
    if let Some((_, lc)) = p.last_key_value() {
        let scale = lc.reciprocal().unwrap();
        for coefficient in p.values_mut() {
            *coefficient = coefficient.multiply(&scale, run).unwrap();
        }
    }
    p
}

fn terms(p: &MultivariateRationalPolynomial) -> Poly {
    p.terms()
        .iter()
        .map(|(m, c)| (Term(m.exponents().try_into().unwrap()), c.clone()))
        .collect()
}

fn buchberger(inputs: &[MultivariateRationalPolynomial], run: &Run) -> Vec<Poly> {
    let mut basis = Vec::new();
    for input in inputs {
        let rest = remainder(terms(input), &basis.iter().collect::<Vec<_>>(), run);
        if !rest.is_empty() {
            basis.push(monic(rest, run));
        }
    }
    let mut j = 1;
    while j < basis.len() {
        for i in 0..j {
            let (f, g) = (&basis[i], &basis[j]);
            let (&a, _) = f.last_key_value().unwrap();
            let (&b, _) = g.last_key_value().unwrap();
            let lcm = Term(std::array::from_fn(|k| a.0[k].max(b.0[k])));
            let mut s = Poly::new();
            subtract_multiple(
                &mut s,
                f,
                quotient(lcm, a).unwrap(),
                &Rational::ONE.negate(),
                run,
            );
            subtract_multiple(&mut s, g, quotient(lcm, b).unwrap(), &Rational::ONE, run);
            let rest = remainder(s, &basis.iter().collect::<Vec<_>>(), run);
            if !rest.is_empty() {
                basis.push(monic(rest, run));
            }
        }
        j += 1;
    }
    let minimal: Vec<_> = basis
        .iter()
        .enumerate()
        .filter_map(|(i, p)| {
            let (&lead, _) = p.last_key_value().unwrap();
            (!basis.iter().enumerate().any(|(j, q)| {
                let (&other, _) = q.last_key_value().unwrap();
                (other != lead || j < i) && quotient(lead, other).is_some()
            }))
            .then_some(p)
        })
        .collect();
    let mut reduced: Vec<_> = minimal
        .iter()
        .enumerate()
        .map(|(i, &p)| {
            let others: Vec<_> = minimal
                .iter()
                .enumerate()
                .filter_map(|(j, &q)| (i != j).then_some(q))
                .collect();
            monic(remainder(p.clone(), &others, run), run)
        })
        .collect();
    reduced.sort_by(|a, b| {
        b.last_key_value()
            .unwrap()
            .0
            .cmp(a.last_key_value().unwrap().0)
    });
    reduced
}

fn powers(indices: &[usize]) -> Powers {
    let mut result = [0; VARIABLES];
    for &index in indices {
        result[index] += 1;
    }
    result
}

fn polynomial(
    entries: impl IntoIterator<Item = (Powers, Integer)>,
) -> MultivariateIntegerPolynomial {
    MultivariateIntegerPolynomial::new(
        VARIABLES,
        ORDER,
        entries
            .into_iter()
            .map(|(p, c)| (Monomial::new(p.to_vec()), c))
            .collect(),
    )
    .unwrap()
}

fn generators(lead: Integer, tail: Integer) -> Vec<MultivariateIntegerPolynomial> {
    vec![
        polynomial([
            (powers(&[0, 0]), Integer::ONE),
            (powers(&[1, 2]), Integer::ONE),
        ]),
        polynomial([(powers(&[0, 1]), lead), (powers(&[2, 2]), tail)]),
        polynomial([(powers(&[1, 1]), Integer::ONE)]),
        polynomial([(powers(&[3]), Integer::ONE)]),
        polynomial([(powers(&[4]), Integer::ONE)]),
        polynomial([(powers(&[5]), Integer::ONE)]),
    ]
}

// Dense but redundant: x5 times the sum of all degree-two monomials.
// Keep the ideal small enough for a plain all-pairs oracle while supplying
// several generators of each degree.
fn with_redundancy(
    mut input: Vec<MultivariateIntegerPolynomial>,
) -> Vec<MultivariateIntegerPolynomial> {
    input.push(polynomial((0..VARIABLES).flat_map(|i| {
        (i..VARIABLES).map(move |j| (powers(&[5, i, j]), Integer::ONE))
    })));
    input.push(input[0].clone());
    input
}

fn verify(
    input: &[MultivariateIntegerPolynomial],
    run: &Run,
) -> Vec<MultivariateRationalPolynomial> {
    let rational: Vec<_> = input.iter().map(super::to_rational).collect();
    let expected = buchberger(&rational, run);
    let actual = MultivariateRationalPolynomial::groebner_basis(&rational, run).unwrap();
    assert!(
        actual.iter().map(terms).eq(expected),
        "unexpected exact basis: {actual:?}"
    );
    actual
}

/// F4 alone gives the basis that [`verify`] has compared.
fn verify_f4(input: &[MultivariateIntegerPolynomial], run: &Run) {
    let algorithm = GroebnerAlgorithm::F4;
    let f4 = MultivariateIntegerPolynomial::groebner_basis_by(algorithm, input, None, run)
        .unwrap()
        .expect("F4 gives the basis");
    let public = MultivariateIntegerPolynomial::groebner_basis(input, run).unwrap();
    assert_eq!(f4, public);
}

#[test]
fn nonradical_basis_is_invariant_under_redundant_generators() {
    let _guard = start();
    let run = Run::unlimited();
    let input = generators(Integer::ONE, Integer::ONE);
    let baseline = verify(&input, &run);
    let mut padded = with_redundancy(input);
    assert_eq!(verify(&padded, &run), baseline);
    padded.reverse();
    assert_eq!(verify(&padded, &run), baseline);
}

#[test]
fn agreeing_unlucky_primes_do_not_erase_a_necessary_s_pair() {
    let _guard = start();
    let run = Run::unlimited();
    // The first two images agree, but x0*x2² is lost in both because the
    // x2² coefficient vanishes without changing its generator's lead.
    let input = with_redundancy(generators(
        Integer::ONE,
        Integer::from_u64(FIRST_PRIME * SECOND_PRIME),
    ));
    let lost = Monomial::new(powers(&[0, 2, 2]).to_vec());
    for p in [FIRST_PRIME, SECOND_PRIME] {
        let modulo = MultivariateIntegerPolynomial::groebner_basis_modulo(
            &input,
            Modulus::new(p).unwrap(),
            &run,
        )
        .unwrap();
        assert!(!modulo.iter().any(|g| g.leading_term().unwrap().0 == lost));
    }
    let actual = verify(&input, &run);
    verify_f4(&input, &run);
    assert!(actual.iter().any(|p| p.leading_term().unwrap().0 == lost));
}

#[test]
#[ignore = "slow: exact rational reconstruction of large numerators and denominators"]
fn small_modular_coefficients_do_not_certify_a_wrong_rational_lift() {
    let _guard = start();
    let run = Run::unlimited();
    // The first prime sees a ratio of one; over Q the numerator and
    // denominator are both large and the ratio is not one.
    let denominator = Integer::ONE.shift_left(145).add(&Integer::ONE);
    let numerator = denominator.add(&Integer::from_u64(FIRST_PRIME).shift_left(145));
    let input = with_redundancy(generators(denominator, numerator));
    verify(&input, &run);
    verify_f4(&input, &run);
}

#[test]
fn unit_ideal_survives_homogenization() {
    let _guard = start();
    let run = Run::unlimited();
    let mut input = generators(Integer::ONE, Integer::ONE);
    input.push(polynomial([
        (powers(&[0, 0]), Integer::ONE),
        (powers(&[1, 2]), Integer::ONE),
        (powers(&[]), Integer::from_u64(FIRST_PRIME).negate()),
    ]));
    let actual = verify(&with_redundancy(input), &run);
    let one = super::to_rational(&polynomial([(powers(&[]), Integer::ONE)]));
    assert_eq!(actual, [one]);
}

#[test]
fn a_modular_basis_containing_all_inputs_can_fail_an_exact_s_pair() {
    let _guard = start();
    let run = Run::unlimited();
    let n = |x| Integer::from_i64(x);
    // f=x²+2048yz, g=xy-z², h=y²+1024yz, i=xz²+z³,
    // j=yz²+1024z³, and z⁴. These are already reduced modulo p.
    // Over Q every input still belongs to the proposed ideal, but
    // y*f-x*g reduces to (2048*1024²-1)z³ = p*z³, not zero, for p = 2^31-1.
    let input = with_redundancy(vec![
        polynomial([(powers(&[0, 0]), Integer::ONE), (powers(&[1, 2]), n(2048))]),
        polynomial([(powers(&[0, 1]), Integer::ONE), (powers(&[2, 2]), n(-1))]),
        polynomial([(powers(&[1, 1]), Integer::ONE), (powers(&[1, 2]), n(1024))]),
        polynomial([
            (powers(&[0, 2, 2]), Integer::ONE),
            (powers(&[2, 2, 2]), Integer::ONE),
        ]),
        polynomial([
            (powers(&[1, 2, 2]), Integer::ONE),
            (powers(&[2, 2, 2]), n(1024)),
        ]),
        polynomial([(powers(&[2, 2, 2, 2]), Integer::ONE)]),
        polynomial([(powers(&[3]), Integer::ONE)]),
        polynomial([(powers(&[4]), Integer::ONE)]),
        polynomial([(powers(&[5]), Integer::ONE)]),
    ]);
    let z_cubed = Monomial::new(powers(&[2, 2, 2]).to_vec());
    let image = MultivariateIntegerPolynomial::groebner_basis_modulo(
        &input,
        Modulus::new((1 << 31) - 1).unwrap(),
        &run,
    )
    .unwrap();
    assert!(!image.iter().any(|g| g.leading_term().unwrap().0 == z_cubed));
    let exact = verify(&input, &run);
    verify_f4(&input, &run);
    assert!(exact.iter().any(|g| g.leading_term().unwrap().0 == z_cubed));
}

fn cubic_closed_ideal(
    q: &Integer,
    leading: Integer,
    tail: Integer,
) -> Vec<MultivariateIntegerPolynomial> {
    // Variables x,y,z,w,u,v. Before adding monomial cubics, the exact
    // reduction of y*f-x*g cancels y²z, z²w, then w²u. The last update
    // shares the zuv column with the first reducer. Closing the ideal
    // under all cubics keeps the independent oracle small.
    let a = Integer::ONE.shift_left(736).subtract(&Integer::ONE);
    let qe = q.multiply(&a, &Run::unlimited()).unwrap();
    let mut input = vec![
        polynomial([
            (powers(&[0, 0]), Integer::ONE),
            (powers(&[1, 2]), a.clone()),
        ]),
        polynomial([(powers(&[0, 1]), Integer::ONE)]),
        polynomial([
            (powers(&[1, 1]), Integer::ONE),
            (powers(&[2, 3]), a),
            (powers(&[4, 5]), Integer::ONE),
        ]),
        polynomial([
            (powers(&[2, 2]), q.clone()),
            (powers(&[3, 4]), qe),
            (powers(&[5, 5]), Integer::ONE),
        ]),
        polynomial([(powers(&[3, 3]), leading), (powers(&[2, 5]), tail)]),
    ];
    for i in 0..VARIABLES {
        for j in i..VARIABLES {
            for k in j..VARIABLES {
                let cubic = powers(&[i, j, k]);
                if cubic[0] < 2
                    && cubic[1] < 2
                    && cubic[2] < 2
                    && cubic[3] < 2
                    && (cubic[0] == 0 || cubic[1] == 0)
                {
                    input.push(polynomial([(cubic, Integer::ONE)]));
                }
            }
        }
    }
    input
}

#[test]
#[ignore = "slow: exact certificate at and beyond the signed limb-buffer limit"]
fn signed_s_pair_updates_cross_the_fused_span_limit() {
    let _guard = start();
    let run = Run::unlimited();
    let tail = Integer::ONE.shift_left(736).subtract(&Integer::ONE);
    // The shared column sees a 35×12-limb product when q=1. With
    // q=2^64+1 the first factor grows to 36 limbs, crossing the cap.
    for (q, leading, tail) in [
        (Integer::ONE, Integer::ONE, tail.negate()),
        (Integer::ONE, Integer::from_i64(2), tail.clone()),
        (
            Integer::ONE.shift_left(64).add(&Integer::ONE),
            Integer::from_i64(2),
            tail,
        ),
    ] {
        let input = cubic_closed_ideal(&q, leading, tail);
        verify(&input, &run);
        verify_f4(&input, &run);
    }
}
