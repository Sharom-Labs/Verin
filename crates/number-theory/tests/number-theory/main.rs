//! Number-theory contract tests: public behavior only. One test binary;
//! modules mirror the crate's `src/` tree. Property tests use the seeded
//! generator in `support`; larger sweeps are `#[ignore = "slow: ..."]`.

mod support;

// Installs the counting allocator the test runner reads.
use verin_test_support as _;

mod chinese_remainder;
mod extended_gcd;
mod factorization;
mod modular;
mod primality;
mod residue;
mod roots;
mod sieve;
