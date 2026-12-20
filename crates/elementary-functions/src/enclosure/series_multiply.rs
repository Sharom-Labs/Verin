//! Wide, balanced integer products for the runtime series. The portable
//! arithmetic kernel remains responsible for smaller and lopsided products.

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::fixed::{Result, shift_right};

// Below this range the five evaluations and interpolation cost more
// than the products saved by splitting three ways rather than two.
const TOOM_LIMBS: usize = 160;

pub(super) fn multiply(a: &Integer, b: &Integer, run: &Run) -> Result<Integer> {
    let aw = a.bit_length().div_ceil(64) as usize;
    let bw = b.bit_length().div_ceil(64) as usize;
    let long = aw.max(bw);
    let short = aw.min(bw);
    let n = long.div_ceil(3);
    if short < TOOM_LIMBS || short <= 2 * n || Integer::prefers_native_product(short, long, run) {
        return Ok(a.multiply(b, run)?);
    }
    run.check()?;
    let parts = |x: &Integer| {
        let limbs = x.magnitude_limbs();
        [
            Integer::from_sign_and_limbs(false, limbs[..n].to_vec()),
            Integer::from_sign_and_limbs(false, limbs[n..2 * n].to_vec()),
            Integer::from_sign_and_limbs(false, limbs[2 * n..].to_vec()),
        ]
    };
    let [a0, a1, a2] = parts(a);
    let [b0, b1, b2] = parts(b);
    let a02 = a0.add(&a2);
    let b02 = b0.add(&b2);

    // Regard each magnitude as a quadratic in B=2^(64n). Its product
    // has five coefficients, recovered exactly by interpolation at
    // 0, 1, -1, 2 and infinity.
    let c0 = multiply(&a0, &b0, run)?;
    let c4 = multiply(&a2, &b2, run)?;
    let plus = multiply(&a02.add(&a1), &b02.add(&b1), run)?;
    let minus = multiply(&a02.subtract(&a1), &b02.subtract(&b1), run)?;
    let twice = multiply(
        &a0.add(&a1.shift_left(1)).add(&a2.shift_left(2)),
        &b0.add(&b1.shift_left(1)).add(&b2.shift_left(2)),
        run,
    )?;
    let c2 = shift_right(&plus.add(&minus), 1)
        .subtract(&c0)
        .subtract(&c4);
    let odd = shift_right(&plus.subtract(&minus), 1);
    let at_two = shift_right(
        &twice
            .subtract(&c0)
            .subtract(&c2.shift_left(2))
            .subtract(&c4.shift_left(4)),
        1,
    );
    // odd = c1 + c3 and at_two = c1 + 4*c3, so the division is exact.
    let c3 = super::fast_quotient::short(&at_two.subtract(&odd), 3);
    let c1 = odd.subtract(&c3);
    let mut result = vec![0; aw + bw];
    for (i, digit) in [c0, c1, c2, c3, c4].into_iter().enumerate() {
        let limbs = digit.magnitude_limbs();
        let (overlap, rest) = result[i * n..].split_at_mut(limbs.len());
        let mut carry = 0u128;
        for (out, &word) in overlap.iter_mut().zip(limbs.iter()) {
            let sum = u128::from(*out) + u128::from(word) + carry;
            *out = sum as u64;
            carry = sum >> 64;
        }
        for out in rest {
            if carry == 0 {
                break;
            }
            let sum = u128::from(*out) + carry;
            *out = sum as u64;
            carry = sum >> 64;
        }
        // Each partial sum is no greater than the final product.
        debug_assert_eq!(carry, 0);
    }
    Ok(Integer::from_sign_and_limbs(
        a.is_negative() != b.is_negative(),
        result,
    ))
}
