//! Exact radix factors for the fractional decimal rounding grid. At modest
//! scales build a power of five with a prepared limb prefix and at most
//! one single-word product, not a chain of increasingly large squares.

use verin_arithmetic::Integer;
use verin_kernel::{Ctx, Error};

// 5^27 fits a positive i64. 5^1024 < 2^2432, so 38 limbs suffice
// for all the prepared blocks. The table takes less than 12 KiB.
const STEP: u32 = 27;
const LIMIT: u32 = 1024;
const LIMBS: usize = 38;
const BLOCKS: usize = (LIMIT / STEP + 1) as usize;

struct Prepared {
    blocks: [[u64; LIMBS]; BLOCKS],
    lengths: [u16; LIMIT as usize + 1],
}

static PREPARED: Prepared = {
    let mut blocks = [[0; LIMBS]; BLOCKS];
    let mut lengths = [1; LIMIT as usize + 1];
    let mut words = [0u64; LIMBS];
    words[0] = 1;
    blocks[0] = words;
    let mut used = 1;
    let mut exponent = 1;
    while exponent <= LIMIT as usize {
        let mut i = 0;
        let mut carry = 0;
        while i < used {
            let product = words[i] as u128 * 5 + carry;
            words[i] = product as u64;
            carry = product >> 64;
            i += 1;
        }
        if carry != 0 {
            words[used] = carry as u64;
            used += 1;
        }
        lengths[exponent] = (64 * used - words[used - 1].leading_zeros() as usize) as u16;
        if exponent.is_multiple_of(STEP as usize) {
            blocks[exponent / STEP as usize] = words;
        }
        exponent += 1;
    }
    Prepared { blocks, lengths }
};

/// Exact bit length without materializing the power (needed to size the
/// first enclosure, before the actual decimal grid is known).
pub(super) fn bit_length(exponent: u32) -> Option<u64> {
    PREPARED
        .lengths
        .get(exponent as usize)
        .copied()
        .map(u64::from)
}

pub(super) fn power(ctx: &Ctx<'_>, exponent: u32) -> Result<Integer, Error> {
    if exponent < STEP {
        return Ok(Integer::from_i64(5i64.pow(exponent)));
    }
    let Some(length) = bit_length(exponent) else {
        return Ok(Integer::from_i64(5).power(exponent, ctx.run())?);
    };
    let block = exponent / STEP;
    let used = u64::from(PREPARED.lengths[(block * STEP) as usize]).div_ceil(64) as usize;
    let words = &PREPARED.blocks[block as usize][..used];
    let minor = exponent % STEP;
    let result = if minor == 0 {
        words.to_vec()
    } else {
        ctx.check()?;
        let factor = u128::from(5u64.pow(minor));
        let mut carry = 0;
        let mut result = Vec::with_capacity(length.div_ceil(64) as usize);
        for &word in words {
            let product = u128::from(word) * factor + carry;
            result.push(product as u64);
            carry = product >> 64;
        }
        if carry != 0 {
            result.push(carry as u64);
        }
        result
    };
    Ok(Integer::from_sign_and_limbs(false, result))
}
