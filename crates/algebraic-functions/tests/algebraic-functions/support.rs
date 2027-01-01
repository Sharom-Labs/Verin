//! Shared helpers: polynomials from integers, a seeded generator, random
//! curves, and integrands.

use verin_algebraic_functions::{
    AlgebraicIntegrand, BasisDerivatives, Coordinates, Element, Extension, Field, Fraction,
    FunctionField, Integral, Limits, OrdinaryDerivation, Polynomial, RationalField, Superelliptic,
    integrate, polynomial, verify,
};
use verin_arithmetic::{Integer, Rational};

/// Random cases per property in the regular tier.
pub const CASES: usize = 12;

pub type Curve<'r> = FunctionField<RationalField<'r>>;

pub fn rational(numerator: i64, denominator: i64, k: &RationalField<'_>) -> Rational {
    Rational::new(
        Integer::from_i64(numerator),
        Integer::from_i64(denominator),
        k.run(),
    )
    .unwrap()
}

/// From integer coefficients, constant term first.
pub fn p(k: &RationalField<'_>, coefficients: &[i64]) -> Polynomial<Rational> {
    Polynomial::new(
        k,
        coefficients
            .iter()
            .map(|&c| k.integer(c).unwrap())
            .collect(),
    )
}

pub fn q(k: &RationalField<'_>, numerator: &[i64], denominator: &[i64]) -> Fraction<Rational> {
    Fraction::new(k, p(k, numerator), p(k, denominator)).unwrap()
}

/// `zⁿ = constant Π g^r`.
pub fn equation(
    k: &RationalField<'_>,
    degree: usize,
    constant: i64,
    factors: &[(usize, &[i64])],
) -> Superelliptic<Rational> {
    Superelliptic {
        degree,
        constant: k.integer(constant).unwrap(),
        factors: factors.iter().map(|&(r, g)| (r, p(k, g))).collect(),
    }
}

pub fn curve<'r>(
    k: &RationalField<'r>,
    equation: &Superelliptic<Rational>,
) -> (Curve<'r>, BasisDerivatives<Rational>) {
    equation.function_field(k, &OrdinaryDerivation).unwrap()
}

/// `numerator / (denominator · √f)`.
pub fn over_root(
    k: &RationalField<'_>,
    numerator: &[i64],
    denominator: &[i64],
    f: &[i64],
) -> AlgebraicIntegrand {
    let below = polynomial::multiply(k, &p(k, denominator), &p(k, f)).unwrap();
    let coefficient = Fraction::new(k, p(k, numerator), below).unwrap();
    AlgebraicIntegrand::with_root(k, 2, q(k, f, &[1]), vec![Fraction::zero(k), coefficient])
        .unwrap()
}

/// `√(first)` and `√(second)` with the coefficients of 1, `√first`,
/// `√second`, and their product.
pub fn two_roots(
    k: &RationalField<'_>,
    first: &[i64],
    second: &[i64],
    coefficients: Vec<Fraction<Rational>>,
) -> AlgebraicIntegrand {
    AlgebraicIntegrand {
        extensions: vec![
            Extension::root(k, 2, vec![q(k, first, &[1])]),
            Extension::root(k, 2, vec![q(k, second, &[1]), Fraction::zero(k)]),
        ],
        coefficients,
    }
}

/// Integrates with the default limits, and checks an elementary answer.
pub fn integral<'r>(
    k: RationalField<'r>,
    integrand: &AlgebraicIntegrand,
) -> Integral<RationalField<'r>> {
    let found = integrate(&k, integrand, &Limits::default()).unwrap();
    if let Integral::Elementary(answer) = &found {
        assert!(verify(&k, integrand, answer).unwrap());
    }
    found
}

/// SplitMix64: a tiny deterministic generator.
pub struct Generator {
    state: u64,
}

impl Generator {
    pub fn new(seed: u64) -> Generator {
        Generator { state: seed }
    }

    pub fn draw(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut mixed = self.state;
        mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        mixed ^ (mixed >> 31)
    }

    /// From `low` to `high`, both included.
    pub fn between(&mut self, low: i64, high: i64) -> i64 {
        low + (self.draw() % (high - low + 1) as u64) as i64
    }

    pub fn polynomial(&mut self, k: &RationalField<'_>, degree: usize) -> Polynomial<Rational> {
        let coefficients: Vec<i64> = (0..=degree).map(|_| self.between(-3, 3)).collect();
        p(k, &coefficients)
    }

    pub fn nonzero_polynomial(
        &mut self,
        k: &RationalField<'_>,
        degree: usize,
    ) -> Polynomial<Rational> {
        loop {
            let found = self.polynomial(k, degree);
            if !found.is_zero() {
                return found;
            }
        }
    }

    /// An irreducible equation of degree 2 to 5 that is unramified at
    /// infinity.
    pub fn equation(&mut self, k: &RationalField<'_>) -> Superelliptic<Rational> {
        loop {
            let degree = self.between(2, 5) as usize;
            let mut factors: Vec<(usize, Polynomial<Rational>)> = Vec::new();
            let mut product = Polynomial::one(k);
            for r in 1..degree {
                if self.between(0, 1) == 0 {
                    continue;
                }
                let size = self.between(1, 2) as usize;
                let g = self.nonzero_polynomial(k, size);
                if g.is_constant() {
                    continue;
                }
                let g = polynomial::monic(k, &g).unwrap();
                product = polynomial::multiply(k, &product, &g).unwrap();
                factors.push((r, g));
            }
            let total: usize = factors.iter().map(|(r, g)| r * g.degree_or_zero()).sum();
            let missing = (degree - total % degree) % degree;
            if missing != 0 {
                let line = p(k, &[self.between(4, 9), 1]);
                product = polynomial::multiply(k, &product, &line).unwrap();
                match factors.iter_mut().find(|(r, _)| *r == missing) {
                    Some((_, g)) => *g = polynomial::multiply(k, g, &line).unwrap(),
                    None => factors.push((missing, line)),
                }
            }
            let slope = polynomial::derivative(k, &product).unwrap();
            let equation = Superelliptic {
                degree,
                constant: k.integer([1, 2, -3][self.between(0, 2) as usize]).unwrap(),
                factors,
            };
            if equation.common_exponent() == 1
                && polynomial::gcd(k, &product, &slope).unwrap().is_constant()
            {
                return equation;
            }
        }
    }

    /// Nonzero coordinates of low degree.
    pub fn coordinates(&mut self, field: &Curve<'_>) -> Coordinates<Rational> {
        loop {
            let found: Coordinates<Rational> = (0..field.degree())
                .map(|_| {
                    let degree = self.between(0, 1) as usize;
                    self.polynomial(field.constants(), degree)
                })
                .collect();
            if found.iter().any(|entry| !entry.is_zero()) {
                return found;
            }
        }
    }

    pub fn element(&mut self, field: &Curve<'_>) -> Element<Rational> {
        let denominator = self.nonzero_polynomial(field.constants(), 1);
        field.element(self.coordinates(field), denominator).unwrap()
    }
}
