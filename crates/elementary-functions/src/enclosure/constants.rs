//! `π`, `log 2`, and `atan(j/8)`, computed once per process at the highest
//! precision asked for so far and reused, as fixed-point integers.
//!
//! A [`Cache`] stores one value `v` at a scale `s` with `|v - c 2^s| <= 2`.
//! A request at scale `w <= s` truncates `v` by `s - w` bits: the stored
//! error shrinks to at most `2 · 2^(w - s) <= 2` units of `2^-w` and the
//! truncation adds less than one more, so every value handed out is within
//! [`CONSTANT_ERROR`] units at the requested scale. A request above `s`
//! computes the constant afresh (outside the lock, so a cancelled run never
//! poisons it) at a scale rounded up for reuse, and keeps the more precise
//! of the stored and the new value.

use std::sync::Mutex;

use verin_arithmetic::{ArithmeticError, Ball, Integer};
use verin_execution::Run;

use super::balls::GUARD;
use super::fast_constants;
use super::fixed::{Result, power_of_two, shift_left, shift_right, to_ball};
use super::limbs::{Magnitude, SignedSum, length_for};
use super::short_constants;

/// Units of `2^-w` within which a constant at scale `w` is guaranteed.
pub(crate) const CONSTANT_ERROR: u64 = 3;

/// The smallest scale computed: enough for 64-bit requests. Larger requests
/// at least double the stored scale, so a run that raises its precision
/// step by step recomputes each constant only a few times.
const SMALLEST_SCALE: u64 = 128;

struct Stored {
    scale: u64,
    /// Within two units of the constant at `scale`.
    value: Integer,
}

pub(crate) struct Cache {
    stored: Mutex<Option<Stored>>,
}

impl Cache {
    const fn new() -> Cache {
        Cache {
            stored: Mutex::new(None),
        }
    }

    /// The constant at `scale`, within [`CONSTANT_ERROR`] units, given
    /// `compute(s)` which returns it at scale `s` within two units.
    fn get(
        &self,
        scale: u64,
        run: &Run,
        compute: impl FnOnce(u64, &Run) -> Result<Integer>,
    ) -> Result<Integer> {
        {
            let stored = self.stored.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(stored) = stored.as_ref()
                && stored.scale >= scale
            {
                return Ok(shift_right(&stored.value, stored.scale - scale));
            }
        }
        let doubled = self
            .stored
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .as_ref()
            .map_or(0, |old| 2 * old.scale);
        let fresh = scale.max(SMALLEST_SCALE).max(doubled).next_multiple_of(64);
        let value = compute(fresh, run)?;
        let mut stored = self.stored.lock().unwrap_or_else(|e| e.into_inner());
        let result = shift_right(&value, fresh - scale);
        if stored.as_ref().is_none_or(|old| old.scale < fresh) {
            *stored = Some(Stored {
                scale: fresh,
                value,
            });
        }
        Ok(result)
    }
}

static PI: Cache = Cache::new();
static LOGARITHM_OF_TWO: Cache = Cache::new();
/// `atan(j/8)` for `j = 1..=7` (index `j - 1`).
static INVERSE_TANGENT_OF_EIGHTHS: [Cache; 7] = [const { Cache::new() }; 7];

/// `π` at `scale`, within [`CONSTANT_ERROR`] units.
pub(crate) fn pi(scale: u64, run: &Run) -> Result<Integer> {
    if scale <= short_constants::SCALE {
        return short_constants::pi(scale, run);
    }
    PI.get(scale, run, |scale, run| {
        if scale >= fast_constants::THRESHOLD {
            fast_constants::pi(scale, run)
        } else {
            compute_pi(scale, run)
        }
    })
}

/// The ball of `π` at `precision` bits (plus guard bits).
pub(crate) fn pi_ball(precision: u64, run: &Run) -> Result<Ball> {
    let scale = precision + GUARD;
    to_ball(pi(scale, run)?, CONSTANT_ERROR, -(scale as i64))
}

/// `log 2` at `scale`, within [`CONSTANT_ERROR`] units.
pub(crate) fn logarithm_of_two(scale: u64, run: &Run) -> Result<Integer> {
    if scale <= short_constants::SCALE {
        return short_constants::logarithm_of_two(scale, run);
    }
    LOGARITHM_OF_TWO.get(scale, run, |scale, run| {
        if scale >= fast_constants::THRESHOLD {
            fast_constants::logarithm_of_two(scale, run)
        } else {
            compute_logarithm_of_two(scale, run)
        }
    })
}

/// `atan(j/8)` for `j` in `1..=7` at `scale`, within [`CONSTANT_ERROR`]
/// units.
pub(crate) fn inverse_tangent_of_eighth(j: u64, scale: u64, run: &Run) -> Result<Integer> {
    INVERSE_TANGENT_OF_EIGHTHS[(j - 1) as usize].get(scale, run, |scale, run| {
        compute_inverse_tangent_of_eighth(j, scale, run)
    })
}

/// `value` with `extra` guard bits dropped, given its error in units at the
/// finer scale; an error too large for the guard is refused rather than
/// returned unbounded.
fn truncate(value: &Integer, error: u64, extra: u64) -> Result<Integer> {
    if error >= 1 << extra {
        return Err(ArithmeticError::NotDetermined);
    }
    Ok(shift_right(value, extra))
}

/// `Σ_{j<n} (-1)^j / ((2j+1) k^(2j+1))` at `scale`, the first `n` terms of
/// `atan(1/k)`, with `n` chosen so the omitted tail (alternating with
/// decreasing terms, so below the first omitted term `k^-(2n+1)`) is below
/// one unit. Returns the sum and its error bound in units.
///
/// `x_0 = ⌊2^scale / k⌋` and `x_{j+1} = ⌊x_j / k²⌋` stand for `k^-(2j+1)`;
/// each floor loses less than one unit and the previous error shrinks by
/// `k²`, so every `x_j` is within `1 / (1 - k^-2) < 2` units. Each term
/// `⌊x_j / (2j+1)⌋` is then within `2 + 1 = 3` units.
fn inverse_tangent_of_reciprocal(
    k: u64,
    quarter_bits: u64,
    scale: u64,
    run: &Run,
) -> Result<(Integer, u64)> {
    // 2^quarter_bits <= k^4. Take the smallest n with
    // quarter_bits * (2*n+1) >= 4*scale, so k^(2*n+1) >= 2^scale.
    let terms = (4 * scale + quarter_bits - 1) / (2 * quarter_bits);
    let limbs = length_for(scale);
    let mut power = Magnitude::of(&power_of_two(scale), limbs)?;
    power.divide(k);
    atan_sum(
        k,
        terms,
        power,
        Magnitude::zero(limbs),
        SignedSum::new(limbs),
        run,
    )
}

fn atan_sum(
    k: u64,
    terms: u64,
    mut power: Magnitude,
    mut term: Magnitude,
    mut sum: SignedSum,
    run: &Run,
) -> Result<(Integer, u64)> {
    let mut j = 0;
    while j < terms {
        super::exponential::check(run)?;
        term.divide_from(&power, 2 * j + 1);
        sum.add(&term, j % 2 == 1)?;
        power.divide(k * k);
        j += 1;
    }
    Ok((sum.to_integer(), 3 * terms + 1))
}

/// `π = 16 atan(1/5) - 4 atan(1/239)` (Machin) at `scale`, within two units.
fn compute_pi(scale: u64, run: &Run) -> Result<Integer> {
    // At most 132 and 38 terms through 512 bits: the weighted error
    // is at most 16*397 + 4*115 < 2^13. Keep the runtime check below.
    let extra = if scale <= 512 { 13 } else { 32 };
    let working = scale + extra;
    let (fifth, fifth_error) = inverse_tangent_of_reciprocal(5, 9, working, run)?;
    let (small, small_error) = inverse_tangent_of_reciprocal(239, 31, working, run)?;
    let value = shift_left(&fifth, 4).subtract(&shift_left(&small, 2));
    truncate(&value, 16 * fifth_error + 4 * small_error, extra)
}

/// `log 2 = 2 atanh(1/3) = Σ 2 / ((2j+1) 3^(2j+1))` at `scale`, within two
/// units.
///
/// `x_0 = ⌊2^(scale+1) / 3⌋` and `x_{j+1} = ⌊x_j / 9⌋` stand for
/// `2 · 3^-(2j+1)`, each within `1 / (1 - 1/9) < 2` units; each term
/// `⌊x_j / (2j+1)⌋` within 3. The tail after `n` terms is at most
/// `2 · 3^-(2n+1) / (2n+1) · 9/8 <= 3^-(2n+1) < 2^-1.5(2n+1)`, below one unit
/// for `3n >= scale`.
fn compute_logarithm_of_two(scale: u64, run: &Run) -> Result<Integer> {
    // The cache rounds requests up, including doubling on a miss. 32
    // guard bits cover 3 * terms + 1 throughout the supported range.
    let working = scale + 32;
    let terms = working / 3 + 1;
    let limbs = length_for(working);
    let mut power = Magnitude::of(&power_of_two(working + 1), limbs)?;
    power.divide(3);
    let mut term = Magnitude::zero(limbs);
    let mut sum = Magnitude::zero(limbs);
    let mut j = 0;
    while j < terms {
        log_term(&mut sum, &mut term, &power, j, run)?;
        power.divide(9);
        j += 1;
    }
    truncate(&sum.to_integer(false), 3 * terms + 1, 32)
}

pub(super) fn log_term(
    sum: &mut Magnitude,
    term: &mut Magnitude,
    power: &Magnitude,
    j: u64,
    run: &Run,
) -> Result<()> {
    run.check()?;
    term.divide_from(power, 2 * j + 1);
    sum.add(term)
}

/// `atan(j/8)` at `scale`, within two units: Euler's series at `j/8` for
/// `j <= 3`, and `π/4 - atan((8 - j)/(8 + j))` above (the addition formula
/// at `atan 1 = π/4`), where the smaller argument converges faster.
fn compute_inverse_tangent_of_eighth(j: u64, scale: u64, run: &Run) -> Result<Integer> {
    let extra = 32;
    let working = scale + extra;
    if j <= 3 {
        let (sum, error) = euler_inverse_tangent(j, 8, working, run)?;
        return truncate(&sum, error, extra);
    }
    let (sum, error) = euler_inverse_tangent(8 - j, 8 + j, working, run)?;
    // π at scale w - 2 is π/4 at scale w.
    let quarter_pi = pi(working - 2, run)?;
    truncate(&quarter_pi.subtract(&sum), error + CONSTANT_ERROR, extra)
}

/// `atan(p/q)` for `0 < p <= q` by Euler's series
/// `atan x = Σ_n a_n`, `a_0 = x / (1 + x²)`, `a_n = a_(n-1) · 2n y / (2n+1)`
/// with `y = x² / (1 + x²) = p² / (p² + q²) <= 1/2`, at `scale`, with its
/// error in units. Every operation is by a small integer.
///
/// `a_0 = ⌊2^s pq / (p² + q²)⌋` is within one unit, and each later term is
/// a floor of an exact multiple of the previous one by `2n y/(2n+1) < 1/2`,
/// so within `e/2 + 1 < 2` units. The terms are positive and shrink by at
/// least `y`, so the tail after `n` terms is at most `a_n / (1 - y) <=
/// 2 y^n a_0 <= 2 y^n` (`a_0 <= 1/2`): below one unit once `y^n <=
/// 2^-(s+1)`. So the sum is within `2n + 1` units.
fn euler_inverse_tangent(p: u64, q: u64, scale: u64, run: &Run) -> Result<(Integer, u64)> {
    let denominator = p * p + q * q;
    // y <= 2^-per_term with per_term = floor(log2((p² + q²) / p²)) >= 1.
    let ratio = denominator / (p * p);
    let per_term = if ratio >= 128 {
        7
    } else if ratio >= 64 {
        6
    } else if ratio >= 32 {
        5
    } else if ratio >= 16 {
        4
    } else if ratio >= 8 {
        3
    } else if ratio >= 4 {
        2
    } else {
        1
    };
    let terms = (scale + 1) / per_term + 1;
    // Room for a term times 2n p² before its division.
    let limbs = length_for(scale + 64);
    let mut term = Magnitude::of(&shift_left(&Integer::from_u64(p * q), scale), limbs)?;
    term.divide(denominator);
    euler_sum(p, denominator, terms, term, Magnitude::zero(limbs), run)
}

fn euler_sum(
    p: u64,
    denominator: u64,
    terms: u64,
    mut term: Magnitude,
    mut sum: Magnitude,
    run: &Run,
) -> Result<(Integer, u64)> {
    let mut n = 1;
    while n <= terms {
        super::exponential::check(run)?;
        sum.add(&term)?;
        term.multiply_small(2 * n * p * p)?;
        term.divide((2 * n + 1) * denominator);
        n += 1;
    }
    Ok((sum.to_integer(false), 2 * terms + 1))
}
