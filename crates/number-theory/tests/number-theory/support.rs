//! Shared test helpers: runs and a seeded generator.

use std::time::Duration;

use verin_arithmetic::Integer;
use verin_execution::{CancelToken, Clock, EngineMemory, FakeClock, Limits, Run};

/// Property-test cases per test in the regular tier (debug build, < 1 ms).
pub const CASES: usize = 24;

/// Cases for the slow sweeps.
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

pub fn integer(value: i128) -> Integer {
    Integer::from_i128(value)
}

pub fn parse(text: &str) -> Integer {
    Integer::parse_decimal(text, &run()).unwrap()
}

/// `2^exponent - 1`.
pub fn mersenne(exponent: u32) -> Integer {
    integer(2)
        .power(exponent, &run())
        .unwrap()
        .subtract(&Integer::ONE)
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

    /// A value of random bit width in `1..=64` bits.
    pub fn sized_u64(&mut self) -> u64 {
        let bits = 1 + self.below(64);
        self.next_u64() >> (64 - bits)
    }

    pub fn coin(&mut self) -> bool {
        self.next_u64() & 1 == 1
    }

    /// An integer of up to `max_limbs` limbs, random sign.
    pub fn integer(&mut self, max_limbs: usize) -> Integer {
        let length = self.below(max_limbs as u64 + 1) as usize;
        let mut limbs = Vec::with_capacity(length);
        for _ in 0..length {
            limbs.push(self.next_u64());
        }
        Integer::from_sign_and_limbs(self.coin(), limbs)
    }
}
