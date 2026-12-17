//! Shared test helpers: runs, a seeded generator, and polynomial builders.

use std::hash::{DefaultHasher, Hash, Hasher};
use std::time::Duration;

use cedar_arithmetic::{Integer, Rational};
use cedar_execution::{CancelToken, Clock, EngineMemory, FakeClock, Limits, Run};
use cedar_number_theory::Modulus;
use cedar_polynomials::{IntegerPolynomial, ModularPolynomial, RationalPolynomial};

/// Property-test cases per test in the regular tier (debug build, < 1 ms).
pub const CASES: usize = 12;

/// Cases for the slow sweeps.
pub const MANY_CASES: usize = 2_000;

/// A prime just below 2^63 and a small one.
pub const LARGE_PRIME: u64 = 9_223_372_036_854_775_783;
pub const SMALL_PRIME: u64 = 101;

pub fn run() -> Run {
    Run::unlimited()
}

/// A run whose fake clock is already past its one-second time limit.
pub fn expired_run() -> Run {
    let clock = FakeClock::new();
    clock.advance(Duration::from_secs(2));
    let limits = Limits {
        time_limit: Some(Duration::from_secs(1)),
        ..Limits::default()
    };
    Run::new(
        limits,
        Clock::Fake(clock),
        CancelToken::new(),
        EngineMemory::new(),
        1,
    )
}

pub fn integer(value: i64) -> Integer {
    Integer::from_i64(value)
}

pub fn rational(numerator: i64, denominator: i64) -> Rational {
    Rational::new(integer(numerator), integer(denominator), &run()).unwrap()
}

pub fn modulus(value: u64) -> Modulus {
    Modulus::new(value).unwrap()
}

/// From small coefficients, constant term first.
pub fn polynomial(coefficients: &[i64]) -> IntegerPolynomial {
    IntegerPolynomial::from_i64s(coefficients)
}

pub fn rational_polynomial(coefficients: &[(i64, i64)]) -> RationalPolynomial {
    RationalPolynomial::new(coefficients.iter().map(|&(n, d)| rational(n, d)).collect())
}

pub fn hash_of<T: Hash>(value: &T) -> u64 {
    let mut hasher = DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
}

/// SplitMix64: a tiny deterministic generator.
pub struct Generator {
    state: u64,
}

impl Generator {
    pub fn new(seed: u64) -> Generator {
        Generator { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// Uniform in `0..bound`; `bound` must be positive.
    pub fn below(&mut self, bound: u64) -> u64 {
        self.next_u64() % bound
    }

    pub fn coin(&mut self) -> bool {
        self.next_u64() & 1 == 1
    }

    /// A coefficient biased toward zero, small values, and limb edges.
    pub fn coefficient(&mut self, max_limbs: usize) -> Integer {
        match self.below(8) {
            0 => Integer::ZERO,
            1 | 2 => integer(self.below(21) as i64 - 10),
            3 => Integer::from_sign_and_limbs(self.coin(), vec![u64::MAX; max_limbs.max(1)]),
            _ => {
                let length = 1 + self.below(max_limbs.max(1) as u64) as usize;
                let limbs = (0..length).map(|_| self.next_u64()).collect();
                Integer::from_sign_and_limbs(self.coin(), limbs)
            }
        }
    }

    /// A polynomial of degree below `max_length` (possibly zero).
    pub fn polynomial(&mut self, max_length: usize, max_limbs: usize) -> IntegerPolynomial {
        let length = self.below(max_length as u64 + 1) as usize;
        IntegerPolynomial::new((0..length).map(|_| self.coefficient(max_limbs)).collect())
    }

    /// A polynomial with small coefficients in `-bound..=bound`.
    pub fn small_polynomial(&mut self, max_length: usize, bound: i64) -> IntegerPolynomial {
        let length = self.below(max_length as u64 + 1) as usize;
        let span = 2 * bound as u64 + 1;
        IntegerPolynomial::new(
            (0..length)
                .map(|_| integer(self.below(span) as i64 - bound))
                .collect(),
        )
    }

    /// A nonzero polynomial of exactly degree `degree` with small
    /// coefficients.
    pub fn small_polynomial_of_degree(&mut self, degree: usize, bound: i64) -> IntegerPolynomial {
        let span = 2 * bound as u64 + 1;
        let mut coefficients: Vec<Integer> = (0..degree)
            .map(|_| integer(self.below(span) as i64 - bound))
            .collect();
        let mut leading = self.below(bound as u64) as i64 + 1;
        if self.coin() {
            leading = -leading;
        }
        coefficients.push(integer(leading));
        IntegerPolynomial::new(coefficients)
    }

    pub fn modular_polynomial(&mut self, modulus: Modulus, max_length: usize) -> ModularPolynomial {
        let length = self.below(max_length as u64 + 1) as usize;
        let coefficients = (0..length).map(|_| self.next_u64()).collect();
        ModularPolynomial::new(modulus, coefficients)
    }

    pub fn rational_polynomial(&mut self, max_length: usize) -> RationalPolynomial {
        let length = self.below(max_length as u64 + 1) as usize;
        let run = run();
        let coefficients = (0..length)
            .map(|_| {
                let numerator = integer(self.below(41) as i64 - 20);
                let denominator = integer(self.below(12) as i64 + 1);
                Rational::new(numerator, denominator, &run).unwrap()
            })
            .collect();
        RationalPolynomial::new(coefficients)
    }
}

use cedar_polynomials::{
    Monomial, MonomialOrder, MultivariateIntegerPolynomial, MultivariateRationalPolynomial,
};

impl Generator {
    pub fn monomial(&mut self, variable_count: usize, max_exponent: u32) -> Monomial {
        Monomial::new(
            (0..variable_count)
                .map(|_| self.below(max_exponent as u64 + 1) as u32)
                .collect(),
        )
    }

    pub fn order(&mut self) -> MonomialOrder {
        if self.coin() {
            MonomialOrder::Lexicographic
        } else {
            MonomialOrder::GradedReverseLexicographic
        }
    }

    /// Up to `max_terms` terms in three variables with small coefficients.
    pub fn multivariate_integer(
        &mut self,
        order: MonomialOrder,
        max_terms: usize,
    ) -> MultivariateIntegerPolynomial {
        let count = self.below(max_terms as u64 + 1) as usize;
        let terms = (0..count)
            .map(|_| (self.monomial(3, 3), integer(self.below(19) as i64 - 9)))
            .collect();
        MultivariateIntegerPolynomial::new(3, order, terms).unwrap()
    }

    pub fn multivariate_rational(
        &mut self,
        order: MonomialOrder,
        max_terms: usize,
    ) -> MultivariateRationalPolynomial {
        let count = self.below(max_terms as u64 + 1) as usize;
        let terms = (0..count)
            .map(|_| {
                let numerator = self.below(19) as i64 - 9;
                let denominator = self.below(4) as i64 + 1;
                (self.monomial(3, 3), rational(numerator, denominator))
            })
            .collect();
        MultivariateRationalPolynomial::new(3, order, terms, &run()).unwrap()
    }
}
