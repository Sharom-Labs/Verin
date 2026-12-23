//! Integer factorization, primality, and modular arithmetic.
//!
//! Plain monomorphic Rust with simple loops, no outside crates, and no
//! `unsafe`, in the style of `verin-arithmetic`. Long computations take a
//! [`Run`](verin_execution::Run) so they can be cancelled. Search results
//! come with data a checker can verify cheaply: factorizations multiply back
//! and name primes, and the deterministic primality test for `u64` is exact.

mod chinese_remainder;
mod error;
mod extended_gcd;
mod factorization;
mod integers;
mod modular;
mod operations;

mod primality;
mod residue;
mod roots;
mod sieve;

pub use chinese_remainder::chinese_remainder;
pub use error::NumberTheoryError;
pub use extended_gcd::{extended_gcd, extended_gcd_u64, gcd_u64};
pub use factorization::{PrattCertificate, U64Factorization, factor_u64};
pub use modular::Modulus;
pub use operations::register;

pub use primality::{Primality, is_prime_u64, primality};
pub use residue::remainder_u64;
pub use roots::{
    integer_root, integer_square_root, perfect_power, perfect_power_u64, square_root_u64,
};
pub use sieve::primes_up_to;
