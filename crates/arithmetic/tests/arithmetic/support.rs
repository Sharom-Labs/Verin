//! Shared test helpers: runs, a seeded generator, and an independent check
//! of the unique-representation invariant.

use std::time::Duration;

use cedar_arithmetic::{Integer, Rational};
use cedar_execution::{CancelToken, Clock, EngineMemory, FakeClock, Limits, Run};

/// Property-test cases per test in the regular tier (each test must stay
/// well under 1 ms in a debug build).
pub const CASES: usize = 24;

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
    Integer::parse_decimal(text).unwrap()
}

pub fn rational(numerator: i128, denominator: i128) -> Rational {
    Rational::new(integer(numerator), integer(denominator), &run()).unwrap()
}

/// Builds an integer from a sign and little-endian limbs, choosing the
/// representation independently of the library.
pub fn from_limbs(negative: bool, limbs: &[u64]) -> Integer {
    let mut limbs = limbs.to_vec();
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    if limbs.is_empty() {
        return Integer::ZERO;
    }
    if limbs.len() == 1 {
        let limb = limbs[0];
        if !negative && limb <= i64::MAX as u64 {
            return Integer::Small(limb as i64);
        }
        if negative && limb <= 1 << 63 {
            return Integer::Small((limb as i64).wrapping_neg());
        }
    }
    Integer::Big { negative, limbs }
}

/// Panics unless `value` is in the unique representation.
pub fn assert_canonical(value: &Integer) {
    if let Integer::Big { negative, limbs } = value {
        assert!(!limbs.is_empty(), "Big zero");
        assert_ne!(limbs[limbs.len() - 1], 0, "leading zero limb");
        if limbs.len() == 1 {
            let fits = if *negative {
                limbs[0] <= 1 << 63
            } else {
                limbs[0] <= i64::MAX as u64
            };
            assert!(!fits, "Big value that fits in i64: {negative} {limbs:?}");
        }
    }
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
