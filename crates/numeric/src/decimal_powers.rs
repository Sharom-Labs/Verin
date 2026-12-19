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
const CHUNK: i64 = 5i64.pow(STEP);

static BLOCK: [[u64; LIMBS]; BLOCKS] = {
    let mut table = [[0; LIMBS]; BLOCKS];
    table[0][0] = 1;
    let mut block = 1;
    while block < BLOCKS {
        let mut carry = 0;
        let mut i = 0;
        while i < LIMBS {
            let p = (table[block - 1][i] as u128) * (CHUNK as u128) + carry;
            table[block][i] = p as u64;
            carry = p >> 64;
            i += 1;
        }
        assert!(carry == 0);
        block += 1;
    }
    table
};

pub(super) fn power(ctx: &Ctx<'_>, exponent: u32) -> Result<Integer, Error> {
    if exponent < STEP {
        return Ok(Integer::from_i64(5i64.pow(exponent)));
    }
    if exponent > LIMIT {
        return Ok(Integer::from_i64(5).power(exponent, ctx.run())?);
    }
    let words = &BLOCK[(exponent / STEP) as usize];
    let used = words
        .iter()
        .rposition(|word| *word != 0)
        .expect("nonzero power")
        + 1;
    let major = Integer::from_sign_and_limbs(false, words[..used].to_vec());
    let minor = exponent % STEP;
    if minor == 0 {
        return Ok(major);
    }
    Ok(major.multiply(&Integer::from_i64(5i64.pow(minor)), ctx.run())?)
}
