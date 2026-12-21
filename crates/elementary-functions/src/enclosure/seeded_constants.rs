//! Fixed-point seeds for the constant caches. Compute the seeds with exact
//! integer series at build time, then take only the leading words requested.
//! The normal caches still grow arbitrarily beyond the seed precision.

use verin_arithmetic::{Ball, Integer};
use verin_execution::Run;

use super::balls::GUARD;
use super::fixed::{Result, to_ball};

pub(super) const SCALE: u64 = 4096;
const EXTRA: u64 = 16;
const FINE: u64 = SCALE + EXTRA;
const WORDS: usize = (FINE / 64 + 1) as usize;
type Words = [u64; WORDS];

const fn unit() -> Words {
    let mut words = [0; WORDS];
    words[FINE as usize / 64] = 1 << (FINE % 64);
    words
}

const fn divide(mut value: Words, divisor: u64) -> Words {
    let mut remainder = 0;
    let mut i = WORDS;
    while i > 0 {
        i -= 1;
        let current = (remainder << 64) | value[i] as u128;
        value[i] = (current / divisor as u128) as u64;
        remainder = current - value[i] as u128 * divisor as u128;
    }
    value
}

const fn add(mut left: Words, right: Words) -> Words {
    let mut carry = 0;
    let mut i = 0;
    while i < WORDS {
        let sum = left[i] as u128 + right[i] as u128 + carry;
        left[i] = sum as u64;
        carry = sum >> 64;
        i += 1;
    }
    assert!(carry == 0);
    left
}

const fn subtract(mut left: Words, right: Words) -> Words {
    let mut borrow = false;
    let mut i = 0;
    while i < WORDS {
        let (difference, first) = left[i].overflowing_sub(right[i]);
        let (difference, second) = difference.overflowing_sub(borrow as u64);
        left[i] = difference;
        borrow = first || second;
        i += 1;
    }
    assert!(!borrow);
    left
}

const fn shift(mut value: Words, bits: u32) -> Words {
    assert!(value[WORDS - 1] >> (64 - bits) == 0);
    let mut i = WORDS - 1;
    while i > 0 {
        value[i] = (value[i] << bits) | (value[i - 1] >> (64 - bits));
        i -= 1;
    }
    value[0] <<= bits;
    value
}

/// Nested floors give the exact floor of each term. The iteration count
/// ensures the first omitted power is below one fine-scale unit; the
/// alternating tail is smaller, and the positive tail is below two units.
const fn odd_series(k: u64, alternating: bool, power_bits: u64) -> Words {
    let mut j = 0;
    let mut power = divide(unit(), k);
    let mut sum = [0; WORDS];
    while j < FINE.div_ceil(power_bits * 2) {
        let part = divide(power, 2 * j + 1);
        sum = if alternating && j % 2 != 0 {
            subtract(sum, part)
        } else {
            add(sum, part)
        };
        power = divide(power, k * k);
        j += 1;
    }
    sum
}

const fn euler_series() -> Words {
    let (mut sum, mut term, mut k) = (unit(), unit(), 1);
    // For n >= 1, n! >= 2^(n-1), with strict inequality for n >= 3.
    // The omitted tail after the fixed loop is below two fine units.
    while k <= FINE + 1 {
        term = divide(term, k);
        sum = add(sum, term);
        // Later floors are also zero; this only shortens const evaluation.
        if is_zero(&term) {
            break;
        }
        k += 1;
    }
    sum
}

const fn is_zero(words: &Words) -> bool {
    let mut i = 0;
    while i < WORDS {
        if words[i] != 0 {
            return false;
        }
        i += 1;
    }
    true
}

// Less than 2^EXTRA units of error at FINE in each case:
// Machin's pi: 16*(1028+1) + 4*(294+1); 2 atanh(1/3): 2*(2056+2);
// sum 1/k!: at most 4113 floors and two tail units.
static PI: Words = subtract(
    shift(odd_series(5, true, 2), 4),
    shift(odd_series(239, true, 7), 2),
);
static LOG_TWO: Words = shift(odd_series(3, false, 1), 1);
static E: Words = euler_series();

/// One-word constant boxes on the default working grid. The eight
/// following seed bits are neither all zero nor all one, so even the
/// full seed error cannot move the value across an integer grid point.
pub(super) const SHORT_SCALE: u64 = 61;
const fn short_lower(value: &Words) -> i64 {
    const SHIFT: u64 = FINE - SHORT_SCALE;
    const WORD: usize = (SHIFT / 64) as usize;
    const OFFSET: u64 = SHIFT % 64;
    const CHECK: u64 = 8;
    let fraction = (value[WORD] >> (OFFSET - CHECK)) & 255;
    assert!(fraction != 0 && fraction != 255);
    const { assert!(SHIFT - CHECK >= EXTRA) };
    let lower = (value[WORD] >> OFFSET) | (value[WORD + 1] << (64 - OFFSET));
    assert!(lower < i64::MAX as u64);
    lower as i64
}

pub(super) const SHORT_PI: i64 = short_lower(&PI);
pub(super) const SHORT_E: i64 = short_lower(&E);

fn at_scale(value: &Words, scale: u64, run: &Run) -> Result<Integer> {
    run.check()?;
    let drop = FINE - scale;
    let words = &value[(drop / 64) as usize..];
    let low = drop % 64;
    let word = |i| {
        let here = words.get(i).copied().unwrap_or(0);
        if low == 0 {
            here
        } else {
            (here >> low) | (words.get(i + 1).copied().unwrap_or(0) << (64 - low))
        }
    };
    // Each constant is nonnegative and below four.
    if scale <= 124 {
        return Ok(Integer::from_i128(
            i128::from(word(0)) | (i128::from(word(1)) << 64),
        ));
    }
    let limbs = (scale + 2).div_ceil(64) as usize;
    let selected = &words[..limbs];
    let shifted = if low == 0 {
        selected.to_vec()
    } else {
        // All but the last shift have two source limbs. Handle the
        // zero extension at the top once, not for each output limb.
        let mut shifted = Vec::with_capacity(limbs);
        shifted.extend(
            selected[..limbs - 1]
                .iter()
                .zip(&selected[1..])
                .map(|(a, b)| (a >> low) | (b << (64 - low))),
        );
        shifted.push(word(limbs - 1));
        shifted
    };
    Ok(Integer::from_sign_and_limbs(false, shifted))
}

pub(super) fn pi(scale: u64, run: &Run) -> Result<Integer> {
    at_scale(&PI, scale, run)
}

pub(super) fn logarithm_of_two(scale: u64, run: &Run) -> Result<Integer> {
    at_scale(&LOG_TWO, scale, run)
}

pub(super) fn euler(precision: u64, run: &Run) -> Result<Ball> {
    let scale = precision + GUARD;
    let midpoint = at_scale(&E, scale, run)?;
    // At scale <= SCALE the fine result errs by less than one unit.
    // Truncation adds less than one further unit.
    to_ball(midpoint, 2, -(scale as i64))
}
