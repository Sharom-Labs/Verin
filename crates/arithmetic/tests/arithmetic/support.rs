//! Shared test helpers: runs, a seeded generator, and an independent check
//! of the unique-representation invariant.

use std::hash::{DefaultHasher, Hash, Hasher};
use std::time::Duration;

use verin_arithmetic::{Dyadic, Integer, Rational};
use verin_execution::{CancelToken, Clock, EngineMemory, FakeClock, Limits, Run};

/// Property-test cases per test in the regular tier (each test must stay
/// well under 1 ms in a debug build).
pub const CASES: usize = 24;

/// Cases for property tests whose every case is checked against several
/// exact-rational references.
pub const FEW_CASES: usize = 6;

/// Cases for the ignored, slower sweeps (`cargo test -- --ignored`).
pub const MANY_CASES: usize = 20_000;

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

/// A run on a fake clock that never moves, with a one-second time limit.
pub fn unexpired_run() -> Run {
    let limits = Limits {
        time_limit: Some(Duration::from_secs(1)),
        ..Limits::default()
    };
    Run::new(
        limits,
        Clock::Fake(FakeClock::new()),
        CancelToken::new(),
        EngineMemory::new(),
        1,
    )
}

pub fn integer(value: i128) -> Integer {
    Integer::from_i128(value)
}

pub fn parse(text: &str) -> Integer {
    Integer::parse_decimal(text, &run()).unwrap()
}

pub fn rational(numerator: i128, denominator: i128) -> Rational {
    Rational::new(integer(numerator), integer(denominator), &run()).unwrap()
}

/// Builds an integer from a sign and little-endian limbs (leading zero
/// limbs allowed).
pub fn from_limbs(negative: bool, limbs: &[u64]) -> Integer {
    Integer::from_sign_and_limbs(negative, limbs.to_vec())
}

/// Panics unless the public views of `value` agree with each other: a
/// normalized magnitude, `to_i64` exactly when the value fits, a sign that
/// matches `signum`, and a rebuilt value that is equal and hashes equally.
pub fn assert_canonical(value: &Integer) {
    let limbs = value.magnitude_limbs();
    if let Some(top) = limbs.last() {
        assert_ne!(*top, 0, "leading zero limb");
    }
    let negative = value.is_negative();
    assert_eq!(negative, value.signum() < 0);
    let fits = match limbs.len() {
        0 => true,
        1 => {
            if negative {
                limbs[0] <= 1 << 63
            } else {
                limbs[0] <= i64::MAX as u64
            }
        }
        _ => false,
    };
    assert_eq!(value.to_i64().is_some(), fits, "to_i64 for {value:?}");
    let rebuilt = Integer::from_sign_and_limbs(negative, limbs.to_vec());
    assert_eq!(&rebuilt, value);
    assert_eq!(hash_of(&rebuilt), hash_of(value));
}

fn hash_of(value: &Integer) -> u64 {
    let mut hasher = DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
}

pub fn assert_rational_canonical(value: &Rational, run: &Run) {
    assert_canonical(value.numerator());
    assert_canonical(value.denominator());
    assert_eq!(value.denominator().signum(), 1);
    assert_eq!(
        value.numerator().gcd(value.denominator(), run).unwrap(),
        Integer::ONE
    );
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

    /// A limb biased toward carry and borrow edge cases.
    pub fn limb(&mut self) -> u64 {
        match self.below(8) {
            0 => 0,
            1 => u64::MAX,
            2 => 1 << 63,
            3 => self.below(16),
            4 => u64::MAX - self.below(16),
            _ => self.next_u64(),
        }
    }

    /// An `i128` of random bit width (at most 126 bits, so sums and
    /// differences of two of them fit).
    pub fn i128_value(&mut self) -> i128 {
        let bits = self.below(127) as u32;
        let raw = ((self.next_u64() as u128) << 64) | self.next_u64() as u128;
        let magnitude = if bits == 0 { 0 } else { raw >> (128 - bits) };
        let magnitude = (magnitude & ((1u128 << 126) - 1)) as i128;
        if self.coin() { -magnitude } else { magnitude }
    }

    /// An `i128` whose square fits in an `i128`.
    pub fn i128_half(&mut self) -> i128 {
        self.i128_value() >> 64
    }

    /// An integer of up to `max_limbs` limbs, random sign.
    pub fn integer(&mut self, max_limbs: usize) -> Integer {
        let length = self.below(max_limbs as u64 + 1) as usize;
        self.integer_of_length(length)
    }

    /// An integer of exactly `length` limbs (before normalization).
    pub fn integer_of_length(&mut self, length: usize) -> Integer {
        let mut limbs = Vec::with_capacity(length);
        for _ in 0..length {
            limbs.push(self.limb());
        }
        let negative = self.coin();
        from_limbs(negative, &limbs)
    }

    pub fn nonzero_integer(&mut self, max_limbs: usize) -> Integer {
        loop {
            let value = self.integer(max_limbs);
            if !value.is_zero() {
                return value;
            }
        }
    }

    pub fn rational(&mut self, max_limbs: usize, run: &Run) -> Rational {
        let numerator = self.integer(max_limbs);
        let denominator = self.nonzero_integer(max_limbs);
        Rational::new(numerator, denominator, run).unwrap()
    }
}

impl Generator {
    /// A dyadic rational with a mantissa of up to `max_limbs` limbs and an
    /// exponent in `-exponent_range..=exponent_range`.
    pub fn dyadic(&mut self, max_limbs: usize, exponent_range: i64) -> Dyadic {
        let mantissa = self.integer(max_limbs);
        let exponent = self.below(2 * exponent_range as u64 + 1) as i64 - exponent_range;
        Dyadic::from_parts(mantissa, exponent).unwrap()
    }

    pub fn nonzero_dyadic(&mut self, max_limbs: usize, exponent_range: i64) -> Dyadic {
        loop {
            let value = self.dyadic(max_limbs, exponent_range);
            if !value.is_zero() {
                return value;
            }
        }
    }

    /// A precision in bits, biased toward small ones and limb edges.
    pub fn precision(&mut self) -> u64 {
        match self.below(4) {
            0 => 1 + self.below(8),
            1 => 63 + self.below(3),
            _ => 1 + self.below(200),
        }
    }
}
