//! Extended Euclidean algorithm: gcd with Bézout coefficients.

use verin_arithmetic::Integer;
use verin_execution::{Interrupt, Run};

use crate::integers;

/// `gcd(a, b)`, by Stein's binary algorithm; `gcd(0, 0)` is 0.
pub fn gcd_u64(a: u64, b: u64) -> u64 {
    if a == 0 {
        return b;
    }
    if b == 0 {
        return a;
    }
    let common_twos = (a | b).trailing_zeros();
    let mut odd = a >> a.trailing_zeros();
    let mut other = b;
    loop {
        other >>= other.trailing_zeros();
        if odd > other {
            let difference = odd - other;
            odd = other;
            other = difference;
        } else {
            other -= odd;
        }
        if other == 0 {
            return odd << common_twos;
        }
    }
}

/// `(g, s, t)` with `g = gcd(a, b) = s*a + t*b`. `gcd(0, 0)` is 0 with
/// coefficients 0 and 0.
pub fn extended_gcd_u64(a: u64, b: u64) -> (u64, i128, i128) {
    // Invariants: old_r = old_s*a + old_t*b and r = s*a + t*b; all
    // coefficients stay below max(a, b) in magnitude, so i128 suffices.
    // The remainders never exceed the inputs, so the quotient needs only
    // a machine-word division even though the coefficients are wider.
    let mut old_r = a;
    let mut r = b;
    let mut old_s: i128 = 1;
    let mut s: i128 = 0;
    let mut old_t: i128 = 0;
    let mut t: i128 = 1;
    while r != 0 {
        let quotient = old_r / r;
        let next_r = old_r - quotient * r;
        old_r = r;
        r = next_r;
        let quotient = i128::from(quotient);
        let next_s = old_s - quotient * s;
        old_s = s;
        s = next_s;
        let next_t = old_t - quotient * t;
        old_t = t;
        t = next_t;
    }
    if old_r == 0 {
        return (0, 0, 0);
    }
    (old_r, old_s, old_t)
}

/// `(g, s, t)` with `g = gcd(a, b) ≥ 0` and `g = s*a + t*b`. `gcd(0, 0)` is
/// 0 with coefficients 0 and 0. Checks `run` at every division step.
pub fn extended_gcd(
    a: &Integer,
    b: &Integer,
    run: &Run,
) -> Result<(Integer, Integer, Integer), Interrupt> {
    let mut old_r = a.clone();
    let mut r = b.clone();
    let mut old_s = Integer::ONE;
    let mut s = Integer::ZERO;
    let mut old_t = Integer::ZERO;
    let mut t = Integer::ONE;
    while !r.is_zero() {
        run.check()?;
        let (quotient, remainder) = integers::divide_floor(&old_r, &r, run)?;
        old_r = r;
        r = remainder;
        let next_s = old_s.subtract(&quotient.multiply(&s, run)?);
        old_s = s;
        s = next_s;
        let next_t = old_t.subtract(&quotient.multiply(&t, run)?);
        old_t = t;
        t = next_t;
    }
    if old_r.is_zero() {
        return Ok((Integer::ZERO, Integer::ZERO, Integer::ZERO));
    }
    if old_r.is_negative() {
        return Ok((old_r.negate(), old_s.negate(), old_t.negate()));
    }
    Ok((old_r, old_s, old_t))
}
