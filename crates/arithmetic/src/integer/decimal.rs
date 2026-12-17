//! Decimal parsing and printing.
//!
//! Both directions work in chunks of 19 digits (10^19 is the largest power
//! of ten below 2^64). Large values are split in halves at powers
//! 10^(19 2^k): printing divides by them (Knuth's algorithm D) and parsing
//! multiplies by them (Karatsuba), which beats one limb-by-limb pass by a
//! large constant factor (both remain quadratic until division is
//! subquadratic).

use cedar_execution::{Interrupt, Run};

use super::{Integer, Representation};
use crate::magnitude;

/// 10^19.
const CHUNK_BASE: u64 = 10_000_000_000_000_000_000;
const CHUNK_DIGITS: usize = 19;

/// Up to this many chunks, parsing multiplies chunk by chunk.
const PARSE_SPLIT_CHUNKS: usize = 2048;

/// Chunks folded in between two cancellation checks while parsing.
const CHUNKS_PER_CHECK: usize = 256;

/// Up to this many limbs, printing divides limb by limb.
const PRINT_SPLIT_LIMBS: usize = 24;

/// Why decimal text gave no integer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParseIntegerError {
    /// The text is not an optional sign followed by one or more decimal
    /// digits. `position` is the byte offset of the first unexpected
    /// character, or the length of the text when a digit is missing at the
    /// end.
    Malformed { position: usize },
    /// The run stopped the conversion; see [`Interrupt`].
    Interrupted(Interrupt),
}

impl From<Interrupt> for ParseIntegerError {
    fn from(interrupt: Interrupt) -> ParseIntegerError {
        ParseIntegerError::Interrupted(interrupt)
    }
}

impl Integer {
    /// Parses an optional `+` or `-` sign followed by one or more decimal
    /// digits (ASCII `0`-`9`). Leading zeros are allowed; nothing else is
    /// (no spaces, underscores, or other bases). Long texts check `run`
    /// while converting.
    pub fn parse_decimal(text: &str, run: &Run) -> Result<Integer, ParseIntegerError> {
        let bytes = text.as_bytes();
        let mut start = 0;
        let mut negative = false;
        if !bytes.is_empty() && (bytes[0] == b'-' || bytes[0] == b'+') {
            negative = bytes[0] == b'-';
            start = 1;
        }
        if start == bytes.len() {
            return Err(ParseIntegerError::Malformed { position: start });
        }
        let mut index = start;
        while index < bytes.len() && bytes[index] >= b'0' && bytes[index] <= b'9' {
            index += 1;
        }
        if index < bytes.len() {
            return Err(ParseIntegerError::Malformed { position: index });
        }

        let digit_count = bytes.len() - start;
        if digit_count <= 18 {
            // Fits in i64 whatever the digits.
            let mut value: i64 = 0;
            index = start;
            while index < bytes.len() {
                value = value * 10 + (bytes[index] - b'0') as i64;
                index += 1;
            }
            return Ok(Integer::small(if negative { -value } else { value }));
        }

        // Chunk values, most significant first. The first chunk takes the
        // leftover digits so the rest are full.
        let mut chunks: Vec<u64> = Vec::with_capacity(digit_count / CHUNK_DIGITS + 1);
        let mut chunk_end = start + digit_count % CHUNK_DIGITS;
        if chunk_end == start {
            chunk_end = start + CHUNK_DIGITS;
        }
        let mut chunk_start = start;
        while chunk_start < bytes.len() {
            let mut chunk: u64 = 0;
            index = chunk_start;
            while index < chunk_end {
                chunk = chunk * 10 + (bytes[index] - b'0') as u64;
                index += 1;
            }
            chunks.push(chunk);
            chunk_start = chunk_end;
            chunk_end += CHUNK_DIGITS;
        }
        let powers = chunk_powers_below(chunks.len(), run)?;
        let limbs = chunks_to_magnitude(&chunks, 0, chunks.len(), &powers, run)?;
        Ok(Integer::from_sign_magnitude(negative, limbs))
    }

    /// The decimal digits, with a leading `-` for negative values.
    pub fn to_decimal(&self) -> String {
        let mut digits: Vec<u8> = Vec::new();
        match &self.representation {
            Representation::Small(value) => {
                if *value < 0 {
                    digits.push(b'-');
                }
                push_digits(&mut digits, magnitude::magnitude_of_i64(*value), 0);
            }
            Representation::Big { negative, limbs } => {
                if *negative {
                    digits.push(b'-');
                }
                // Chunks of 19 digits, most significant first.
                let mut chunks: Vec<u64> = Vec::with_capacity(limbs.len() * 20 / 19 + 1);
                let mut powers: Vec<Vec<u64>> = Vec::new();
                let mut power = vec![CHUNK_BASE];
                // Afterwards `limbs < powers.len()`-th power: 10^(19 2^level).
                while !magnitude::is_less(magnitude::compare(limbs, &power)) {
                    let square = square_of(&power);
                    powers.push(power);
                    power = square;
                }
                let level = powers.len();
                let value = magnitude::copy_range(limbs, 0, limbs.len());
                push_chunks(value, level, &powers, true, &mut chunks);
                push_digits(&mut digits, chunks[0], 0);
                let mut index = 1;
                while index < chunks.len() {
                    push_digits(&mut digits, chunks[index], CHUNK_DIGITS);
                    index += 1;
                }
            }
        }
        // Only ASCII digits and `-` were pushed, so this never falls back.
        String::from_utf8(digits).unwrap_or_default()
    }
}

/// `value^2`, uncancellable (printing takes no run).
fn square_of(value: &[u64]) -> Vec<u64> {
    // Without a run there is nothing to interrupt.
    magnitude::multiply(value, value, None).unwrap_or_default()
}

/// `powers[k] = 10^(19 2^k)` for every `k` with `2^k < chunk_count`.
fn chunk_powers_below(chunk_count: usize, run: &Run) -> Result<Vec<Vec<u64>>, Interrupt> {
    let mut powers: Vec<Vec<u64>> = Vec::new();
    if chunk_count <= PARSE_SPLIT_CHUNKS {
        return Ok(powers);
    }
    let mut power = vec![CHUNK_BASE];
    let mut span = 1;
    loop {
        if 2 * span >= chunk_count {
            powers.push(power);
            return Ok(powers);
        }
        let square = magnitude::multiply(&power, &power, Some(run))?;
        powers.push(power);
        power = square;
        span *= 2;
    }
}

/// The magnitude whose base-10^19 digits are `chunks[start..end]`, most
/// significant first.
fn chunks_to_magnitude(
    chunks: &[u64],
    start: usize,
    end: usize,
    powers: &[Vec<u64>],
    run: &Run,
) -> Result<Vec<u64>, Interrupt> {
    let count = end - start;
    if count <= PARSE_SPLIT_CHUNKS {
        let mut limbs: Vec<u64> = Vec::with_capacity(count);
        let mut index = start;
        while index < end {
            if (index - start).is_multiple_of(CHUNKS_PER_CHECK) {
                run.check()?;
            }
            magnitude::multiply_add_limb(&mut limbs, CHUNK_BASE, chunks[index]);
            index += 1;
        }
        return Ok(limbs);
    }
    // The low part takes the largest power-of-two number of chunks below
    // `count`: value = high * 10^(19 2^level) + low.
    let mut level = 0;
    while (2usize << level) < count {
        level += 1;
    }
    let low_count = 1usize << level;
    let high = chunks_to_magnitude(chunks, start, end - low_count, powers, run)?;
    let low = chunks_to_magnitude(chunks, end - low_count, end, powers, run)?;
    let scaled = magnitude::multiply(&high, &powers[level], Some(run))?;
    Ok(magnitude::add(&scaled, &low))
}

/// Appends the base-10^19 digits of `value < 10^(19 2^level)`, most
/// significant first: exactly `2^level` of them unless `leading`, in which
/// case leading zero chunks are left out. `powers[k]` is 10^(19 2^k).
fn push_chunks(
    value: Vec<u64>,
    level: usize,
    powers: &[Vec<u64>],
    leading: bool,
    chunks: &mut Vec<u64>,
) {
    if level == 0 || value.len() <= PRINT_SPLIT_LIMBS {
        let mut reversed: Vec<u64> = Vec::new();
        let mut rest = value;
        while !rest.is_empty() {
            let (quotient, remainder) = magnitude::divide_by_limb(&rest, CHUNK_BASE);
            reversed.push(remainder);
            rest = quotient;
        }
        if !leading {
            let width = 1usize << level;
            while reversed.len() < width {
                reversed.push(0);
            }
        }
        let mut index = reversed.len();
        while index > 0 {
            index -= 1;
            chunks.push(reversed[index]);
        }
        return;
    }
    // Without a run there is nothing to interrupt.
    let (high, low) = magnitude::divide(&value, &powers[level - 1], None).unwrap_or_default();
    if leading && high.is_empty() {
        push_chunks(low, level - 1, powers, true, chunks);
    } else {
        push_chunks(high, level - 1, powers, leading, chunks);
        push_chunks(low, level - 1, powers, false, chunks);
    }
}

/// Appends the digits of `value`, padded with leading zeros to `width`.
fn push_digits(digits: &mut Vec<u8>, value: u64, width: usize) {
    let mut reversed: Vec<u8> = Vec::with_capacity(20);
    let mut rest = value;
    while rest != 0 || reversed.is_empty() {
        reversed.push(b'0' + (rest % 10) as u8);
        rest /= 10;
    }
    while reversed.len() < width {
        reversed.push(b'0');
    }
    let mut index = reversed.len();
    while index > 0 {
        index -= 1;
        digits.push(reversed[index]);
    }
}
