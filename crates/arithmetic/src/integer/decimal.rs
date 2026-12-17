//! Decimal parsing and printing.
//!
//! Both directions work in chunks of 19 digits (10^19 is the largest power
//! of ten below 2^64), so they take time quadratic in the number of limbs.

use super::Integer;
use crate::magnitude;

/// 10^19.
const CHUNK_BASE: u64 = 10_000_000_000_000_000_000;
const CHUNK_DIGITS: usize = 19;

/// The text is not an optional sign followed by one or more decimal digits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseIntegerError {
    /// Byte offset of the first unexpected character, or the length of the
    /// text when a digit is missing at the end.
    pub position: usize,
}

impl Integer {
    /// Parses an optional `+` or `-` sign followed by one or more decimal
    /// digits (ASCII `0`-`9`). Leading zeros are allowed; nothing else is
    /// (no spaces, underscores, or other bases).
    pub fn parse_decimal(text: &str) -> Result<Integer, ParseIntegerError> {
        let bytes = text.as_bytes();
        let mut start = 0;
        let mut negative = false;
        if !bytes.is_empty() && (bytes[0] == b'-' || bytes[0] == b'+') {
            negative = bytes[0] == b'-';
            start = 1;
        }
        if start == bytes.len() {
            return Err(ParseIntegerError { position: start });
        }
        let mut index = start;
        while index < bytes.len() && bytes[index] >= b'0' && bytes[index] <= b'9' {
            index += 1;
        }
        if index < bytes.len() {
            return Err(ParseIntegerError { position: index });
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
            return Ok(Integer::Small(if negative { -value } else { value }));
        }

        let mut limbs: Vec<u64> = Vec::with_capacity(digit_count / CHUNK_DIGITS + 1);
        // The first chunk takes the leftover digits so the rest are full.
        let mut chunk_end = start + digit_count % CHUNK_DIGITS;
        if chunk_end == start {
            chunk_end = start + CHUNK_DIGITS;
        }
        let mut chunk_start = start;
        while chunk_start < bytes.len() {
            let mut chunk: u64 = 0;
            let mut scale: u64 = 1;
            index = chunk_start;
            while index < chunk_end {
                chunk = chunk * 10 + (bytes[index] - b'0') as u64;
                scale *= 10;
                index += 1;
            }
            magnitude::multiply_add_limb(&mut limbs, scale, chunk);
            chunk_start = chunk_end;
            chunk_end += CHUNK_DIGITS;
        }
        Ok(Integer::from_sign_magnitude(negative, limbs))
    }

    /// The decimal digits, with a leading `-` for negative values.
    pub fn to_decimal(&self) -> String {
        let mut digits: Vec<u8> = Vec::new();
        match self {
            Integer::Small(value) => {
                if *value < 0 {
                    digits.push(b'-');
                }
                push_digits(&mut digits, magnitude::magnitude_of_i64(*value), 0);
            }
            Integer::Big { negative, limbs } => {
                if *negative {
                    digits.push(b'-');
                }
                // Chunks of 19 digits, least significant first.
                let mut chunks: Vec<u64> = Vec::with_capacity(limbs.len() * 20 / 19 + 1);
                let mut rest = magnitude::copy_range(limbs, 0, limbs.len());
                while !rest.is_empty() {
                    let (quotient, remainder) = magnitude::divide_by_limb(&rest, CHUNK_BASE);
                    chunks.push(remainder);
                    rest = quotient;
                }
                let mut index = chunks.len() - 1;
                push_digits(&mut digits, chunks[index], 0);
                while index > 0 {
                    index -= 1;
                    push_digits(&mut digits, chunks[index], CHUNK_DIGITS);
                }
            }
        }
        match String::from_utf8(digits) {
            Ok(text) => text,
            // Only ASCII digits and `-` were pushed.
            Err(_) => String::new(),
        }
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
