//! Short fixed-point series. The same tail tests and error budgets apply
//! regardless of the requested precision; values below the cache's scale
//! are obtained by truncation, never by treating rounded constants as exact.

use std::sync::OnceLock;

use verin_arithmetic::{Ball, Integer};
use verin_execution::Run;

use super::balls::GUARD;
use super::fixed::{Result, to_ball};

pub(super) const SCALE: u64 = 112;
const GUARD_BITS: u64 = 10;
const UNIT: u128 = 1 << (SCALE + GUARD_BITS);

fn cached(slot: &OnceLock<u128>, compute: fn() -> u128, scale: u64, run: &Run) -> Result<Integer> {
    run.check()?;
    let value = slot.get_or_init(compute) >> (SCALE + GUARD_BITS - scale);
    // The constants are positive and less than four, and scale <= SCALE.
    Ok(Integer::from_i128(value as i128))
}

/// At UNIT's scale, floor(UNIT/k^(2j+1)) is obtained by nested
/// division. Dividing once more gives the exact floor of the j-th term.
/// The alternating tail is below one unit; the positive tail is below
/// two units (the remaining powers form a geometric series).
fn odd_series(k: u128, alternating: bool) -> u128 {
    let (mut sum, mut power, mut index) = (0, UNIT / k, 0);
    while power != 0 {
        let term = power / (2 * index + 1);
        if alternating && index % 2 != 0 {
            sum -= term;
        } else {
            sum += term;
        }
        power /= k * k;
        index += 1;
    }
    sum
}

pub(super) fn pi(scale: u64, run: &Run) -> Result<Integer> {
    static PI: OnceLock<u128> = OnceLock::new();
    // Machin: at most 31 terms for 1/5 and 9 for 1/239 at this
    // scale. Including both tails the error is below 2^GUARD_BITS.
    cached(
        &PI,
        || 16 * odd_series(5, true) - 4 * odd_series(239, true),
        scale,
        run,
    )
}

pub(super) fn logarithm_of_two(scale: u64, run: &Run) -> Result<Integer> {
    static LOG_TWO: OnceLock<u128> = OnceLock::new();
    // 2 atanh(1/3): fewer than 62 terms since 3 > 2.
    cached(&LOG_TWO, || 2 * odd_series(3, false), scale, run)
}

pub(super) fn euler(precision: u64, run: &Run) -> Result<Ball> {
    static E: OnceLock<u128> = OnceLock::new();
    let scale = precision + GUARD;
    let midpoint = cached(
        &E,
        || {
            let (mut sum, mut term, mut k) = (UNIT, UNIT, 1);
            while term != 0 {
                term /= k; // the exact floor of UNIT/k!
                sum += term;
                k += 1;
            }
            // After 1!, each division at least halves the term; at most
            // 123 floored terms, and the omitted tail is less than two units.
            sum
        },
        scale,
        run,
    )?;
    // For each series, the fine-scale error is below one unit at
    // `scale`. Truncation adds less than one further unit.
    to_ball(midpoint, 2, -(scale as i64))
}
