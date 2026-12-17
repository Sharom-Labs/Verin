use std::cmp::Ordering;

use cedar_execution::{Interrupt, Run};

use super::{
    LIMB_BASE, checkpoint, compare, copy_range, leading_zero_bits, shift_left, shift_right, trim,
    zeroed,
};

/// Roughly how many limb products run between two cancellation checks.
const PRODUCTS_PER_CHECK: usize = 16384;

/// Quotient and remainder of `limbs / divisor`; requires `divisor != 0`.
pub(crate) fn divide_by_limb(limbs: &[u64], divisor: u64) -> (Vec<u64>, u64) {
    let mut quotient = zeroed(limbs.len());
    let mut remainder: u128 = 0;
    let mut index = limbs.len();
    while index > 0 {
        index -= 1;
        let current = (remainder << 64) | limbs[index] as u128;
        quotient[index] = (current / divisor as u128) as u64;
        remainder = current % divisor as u128;
    }
    trim(&mut quotient);
    (quotient, remainder as u64)
}

/// Truncated quotient and remainder of `dividend / divisor`; requires a
/// nonzero divisor. Knuth's algorithm D (The Art of Computer Programming,
/// volume 2, section 4.3.1) for divisors of two or more limbs.
pub(crate) fn divide(
    dividend: &[u64],
    divisor: &[u64],
    run: Option<&Run>,
) -> Result<(Vec<u64>, Vec<u64>), Interrupt> {
    if compare(dividend, divisor) == Ordering::Less {
        return Ok((Vec::new(), copy_range(dividend, 0, dividend.len())));
    }
    if divisor.len() == 1 {
        let (quotient, remainder) = divide_by_limb(dividend, divisor[0]);
        let mut remainder_limbs = Vec::new();
        if remainder != 0 {
            remainder_limbs.push(remainder);
        }
        return Ok((quotient, remainder_limbs));
    }

    // D1: normalize so the divisor's top limb has its high bit set.
    let shift = leading_zero_bits(divisor[divisor.len() - 1]) as u64;
    let normalized_divisor = shift_left(divisor, shift);
    let mut remainder = shift_left(dividend, shift);
    if remainder.len() == dividend.len() {
        remainder.push(0);
    }
    let divisor_length = normalized_divisor.len();
    let quotient_length = remainder.len() - divisor_length;
    let mut quotient = zeroed(quotient_length);
    let divisor_top = normalized_divisor[divisor_length - 1] as u128;
    let divisor_next = normalized_divisor[divisor_length - 2] as u128;
    let steps_per_check = 1 + PRODUCTS_PER_CHECK / divisor_length;

    // D2-D7: one quotient limb per step, from the top.
    let mut step = quotient_length;
    while step > 0 {
        step -= 1;
        if step.is_multiple_of(steps_per_check) {
            checkpoint(run)?;
        }
        // D3: estimate the quotient limb from the top two remainder limbs.
        let top = ((remainder[step + divisor_length] as u128) << 64)
            | remainder[step + divisor_length - 1] as u128;
        let mut estimate = top / divisor_top;
        let mut estimate_remainder = top % divisor_top;
        while estimate >= LIMB_BASE
            || estimate * divisor_next
                > ((estimate_remainder << 64) | remainder[step + divisor_length - 2] as u128)
        {
            estimate -= 1;
            estimate_remainder += divisor_top;
            if estimate_remainder >= LIMB_BASE {
                break;
            }
        }

        // D4: subtract estimate * divisor from the remainder window.
        let mut carry: u128 = 0;
        let mut borrow: u128 = 0;
        let mut index = 0;
        while index < divisor_length {
            let product = estimate * normalized_divisor[index] as u128 + carry;
            carry = product >> 64;
            let subtrahend = (product as u64) as u128 + borrow;
            let minuend = remainder[step + index] as u128;
            if minuend >= subtrahend {
                remainder[step + index] = (minuend - subtrahend) as u64;
                borrow = 0;
            } else {
                remainder[step + index] = (minuend + LIMB_BASE - subtrahend) as u64;
                borrow = 1;
            }
            index += 1;
        }
        let subtrahend = carry + borrow;
        let minuend = remainder[step + divisor_length] as u128;
        let went_negative = minuend < subtrahend;
        if went_negative {
            remainder[step + divisor_length] = (minuend + LIMB_BASE - subtrahend) as u64;
        } else {
            remainder[step + divisor_length] = (minuend - subtrahend) as u64;
        }

        // D5-D6: the estimate was one too large (rare); add the divisor back.
        if went_negative {
            estimate -= 1;
            let mut add_carry: u128 = 0;
            index = 0;
            while index < divisor_length {
                let sum =
                    remainder[step + index] as u128 + normalized_divisor[index] as u128 + add_carry;
                remainder[step + index] = sum as u64;
                add_carry = sum >> 64;
                index += 1;
            }
            // The final carry cancels the borrow out of the top limb.
            let top_sum = remainder[step + divisor_length] as u128 + add_carry;
            remainder[step + divisor_length] = top_sum as u64;
        }
        quotient[step] = estimate as u64;
    }

    // D8: undo the normalization.
    trim(&mut quotient);
    trim(&mut remainder);
    let remainder = shift_right(&remainder, shift);
    Ok((quotient, remainder))
}
