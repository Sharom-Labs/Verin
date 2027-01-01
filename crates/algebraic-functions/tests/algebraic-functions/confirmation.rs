//! The identity of the second proof, on functions over a prime field.

use verin_algebraic_functions::confirmation::identity_holds;
use verin_algebraic_functions::{
    Algebra, AlgebraicIntegrand, Extension, Fraction, IncompleteReason, Integral, Limits,
    Polynomial, PrimeField, RationalField, integrate,
};
use verin_execution::Run;

use crate::support::{Generator, q};

type Integrand = AlgebraicIntegrand<u64>;

fn polynomial(k: &PrimeField<'_>, random: &mut Generator, degree: usize) -> Polynomial<u64> {
    let coefficients = (0..=degree).map(|_| random.draw() % k.prime()).collect();
    Polynomial::new(k, coefficients)
}

fn whole(k: &PrimeField<'_>, random: &mut Generator, degree: usize) -> Fraction<u64> {
    Fraction::from_polynomial(k, polynomial(k, random, degree))
}

/// A cubic's root of random degree, or a square root over a square root.
fn extensions(k: &PrimeField<'_>, random: &mut Generator) -> Vec<Extension<u64>> {
    let degree = random.between(2, 4) as usize;
    let first = Extension::root(k, degree, vec![whole(k, random, 3)]);
    if degree > 2 {
        return vec![first];
    }
    let radicand = vec![whole(k, random, 1), whole(k, random, 0)];
    vec![first, Extension::root(k, 2, radicand)]
}

fn sum(k: &PrimeField<'_>, a: &[Fraction<u64>], b: &[Fraction<u64>]) -> Vec<Fraction<u64>> {
    let terms = a.iter().zip(b);
    terms.map(|(x, y)| x.add(y, k).unwrap()).collect()
}

/// `v′ + c u′/u` with random `u`, `v`, and `c`.
fn derivative(k: &PrimeField<'_>, random: &mut Generator) -> Option<Integrand> {
    let extensions = extensions(k, random);
    let algebra = Algebra::new(k, &extensions).ok()?;
    let mut element = || -> Vec<Fraction<u64>> {
        let size = algebra.dimension();
        (0..size).map(|_| whole(k, random, 1)).collect()
    };
    let (u, v) = (element(), element());
    let quotient = algebra
        .multiply(
            k,
            &algebra.derivative(k, &u).unwrap(),
            &algebra.inverse(k, &u).unwrap()?,
        )
        .unwrap();
    let c = random.draw() % k.prime();
    let scaled: Vec<_> = quotient.iter().map(|q| q.scale(&c, k).unwrap()).collect();
    Some(AlgebraicIntegrand {
        coefficients: sum(k, &algebra.derivative(k, &v).unwrap(), &scaled),
        extensions,
    })
}

#[test]
#[ignore = "slow: random derivatives modulo primes"]
fn the_identity_holds_for_derivatives() {
    let run = Run::unlimited();
    let mut random = Generator::new(51);
    for prime in [5, 7, 13] {
        let k = PrimeField::new(&run, prime).unwrap();
        let Some(h) = derivative(&k, &mut random) else {
            continue;
        };
        assert_ne!(identity_holds(&k, &h, 1).unwrap(), Some(false), "{h:?}");
    }
}

/// `dx/y` on `y² = x³ + a x + b` is mapped to the Hasse invariant times
/// itself, so the identity holds where that is 0 or 1.
#[test]
fn a_differential_without_poles_depends_on_the_number_of_points() {
    let run = Run::unlimited();
    for prime in [5_u64, 7, 11] {
        let k = PrimeField::new(&run, prime).unwrap();
        let cubic = Polynomial::new(&k, vec![1, 2, 0, 1]);
        let value = |x: u64| (x * x * x + 2 * x + 1) % prime;
        // 59 is the only odd prime in the discriminant.
        let affine: usize = (0..prime)
            .map(|x| (0..prime).filter(|y| y * y % prime == value(x)).count())
            .sum();
        let trace = (prime as i64 - affine as i64).rem_euclid(prime as i64);
        let radicand = Fraction::from_polynomial(&k, cubic);
        let over = radicand.inverse(&k).unwrap();
        let h = AlgebraicIntegrand::with_root(&k, 2, radicand, vec![Fraction::zero(&k), over]);
        let holds = identity_holds(&k, &h.unwrap(), 1).unwrap();
        assert_eq!(holds, Some(trace == 0 || trace == 1), "{prime}");
    }
}

/// `y² = f` and `z² = 2 z + f − 1` with `z = y + 1` are the same function,
/// and only the first one is treated as a root.
#[test]
#[ignore = "slow: random derivatives modulo primes"]
fn a_root_and_its_equation_agree() {
    let run = Run::unlimited();
    let k = PrimeField::new(&run, 7).unwrap();
    let mut random = Generator::new(52);
    for _ in 0..6 {
        let f = whole(&k, &mut random, 3);
        let (a, b) = (whole(&k, &mut random, 1), whole(&k, &mut random, 1));
        let root = AlgebraicIntegrand::with_root(&k, 2, f.clone(), vec![a.clone(), b.clone()]);
        let one = Fraction::from_polynomial(&k, Polynomial::one(&k));
        let minus = one.negate(&k).unwrap();
        let equation = AlgebraicIntegrand {
            extensions: vec![Extension {
                degree: 2,
                power: vec![f.add(&minus, &k).unwrap(), one.scale(&2, &k).unwrap()],
            }],
            coefficients: vec![a.add(&b.negate(&k).unwrap(), &k).unwrap(), b],
        };
        assert_eq!(
            identity_holds(&k, &root.unwrap(), 2).unwrap(),
            identity_holds(&k, &equation, 2).unwrap()
        );
    }
}

/// `h = x y²` with `y³ = x³ + 1`, a differential of the second kind,
/// satisfies the identity modulo 7 and 13, but not modulo 5.
#[test]
fn a_differential_that_primes_of_degree_one_do_not_refute() {
    let run = Run::unlimited();
    for (prime, expected) in [(7, true), (13, true), (5, false)] {
        let k = PrimeField::new(&run, prime).unwrap();
        let whole = |c: Vec<u64>| Fraction::from_polynomial(&k, Polynomial::new(&k, c));
        let zero = Fraction::zero(&k);
        let coefficients = vec![zero.clone(), zero, whole(vec![0, 1])];
        let h = AlgebraicIntegrand::with_root(&k, 3, whole(vec![1, 0, 0, 1]), coefficients);
        // The residues at infinity are in the field of the cube roots of 1.
        assert_eq!(identity_holds(&k, &h.unwrap(), 2).unwrap(), Some(expected));
    }
}

/// A claim that is true (the orders modulo two primes differ), and that the
/// second proof can't confirm at any prime. Then nothing is claimed.
#[test]
#[ignore = "slow: reduces at many primes"]
fn a_claim_without_a_second_proof_is_not_made() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let zero = Fraction::zero(&k);
    let radicand = q(&k, &[-1, 0, 3, -1], &[1]);
    let coefficients = vec![zero.clone(), zero, q(&k, &[2, -3], &[-2, 1])];
    let integrand = AlgebraicIntegrand::with_root(&k, 3, radicand, coefficients).unwrap();
    let limits = Limits::default();
    let limit = limits.confirmation_prime;
    assert!(matches!(
        integrate(&k, &integrand, &limits).unwrap(),
        Integral::Incomplete(IncompleteReason::Confirmation { limit: l }) if l == limit
    ));
}
