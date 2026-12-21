//! Ownership-aware variants of integer kernels for unverified search code.

use verin_execution::{Interrupt, Run};

use super::{Integer, Representation};
use crate::magnitude;

impl Integer {
    /// Computes `scale * self + other_scale * other` in one bounded limb
    /// buffer. An absent scale is one. Returns `None` for a large span, so
    /// the caller can use the ordinary cancellable multiplication kernels.
    #[doc(hidden)]
    pub fn try_sum_products(
        &self,
        scale: Option<&Integer>,
        other_scale: &Integer,
        other: &Integer,
    ) -> Option<Integer> {
        let mut buffer = Vec::new();
        let negative = self.sum_products_into(scale, other_scale, other, &mut buffer)?;
        Some(Self::from_sign_magnitude(negative, buffer))
    }

    /// The same bounded product sum, reusing the replaced value's limb
    /// buffer for the next update. Returns false without changing `self`
    /// if the span exceeds the bounded kernel.
    #[doc(hidden)]
    pub fn try_assign_sum_products(
        &mut self,
        scale: Option<&Self>,
        other_scale: &Self,
        other: &Self,
        buffer: &mut Vec<u64>,
    ) -> bool {
        let Some(negative) = self.sum_products_into(scale, other_scale, other, buffer) else {
            return false;
        };
        let updated = Self::from_sign_magnitude(negative, std::mem::take(buffer));
        if let Representation::Big { limbs, .. } =
            std::mem::replace(&mut self.representation, updated.representation)
        {
            *buffer = limbs;
        }
        true
    }

    fn sum_products_into(
        &self,
        scale: Option<&Self>,
        other_scale: &Self,
        other: &Self,
        out: &mut Vec<u64>,
    ) -> Option<bool> {
        const MAX_WORDS: usize = 48;
        let one = Self::ONE;
        let scale = scale.unwrap_or(&one);
        let left_negative = self.is_negative() != scale.is_negative();
        let right_negative = other.is_negative() != other_scale.is_negative();
        let mut a = [0];
        let mut b = [0];
        let mut c = [0];
        let mut d = [0];
        let a = self.words(&mut a);
        let b = scale.words(&mut b);
        let c = other.words(&mut c);
        let d = other_scale.words(&mut d);
        // One high word is enough to contain both carries and the sign.
        let width = 1 + (a.len() + b.len()).max(c.len() + d.len());
        if width > MAX_WORDS {
            return None;
        }
        out.clear();
        out.resize(width, 0);
        if b == [1] {
            out[..a.len()].copy_from_slice(a);
        } else {
            accumulate_product::<false>(out, a, b);
        }
        if left_negative == right_negative {
            accumulate_product::<false>(out, c, d);
        } else {
            accumulate_product::<true>(out, c, d);
        }
        // The accumulator is relative to the sign of the first product.
        // Each partial sum is computed modulo 2^(64*width), but the spare
        // word exposes the sign and makes the final signed sum unique.
        let negative = out[width - 1] >> 63 != 0;
        if negative {
            let mut carry = true;
            for word in out {
                (*word, carry) = (!*word).overflowing_add(u64::from(carry));
            }
        }
        Some(left_negative != negative)
    }

    /// Multiply by `other`, reusing an owned magnitude for a one-limb factor.
    pub fn multiply_assign(&mut self, other: &Integer, run: &Run) -> Result<(), Interrupt> {
        let mut word = [0];
        if let &[factor] = other.words(&mut word)
            && let Representation::Big { negative, limbs } = &mut self.representation
        {
            let sign = *negative != other.is_negative();
            if factor != 1 {
                magnitude::multiply_add_limb(limbs, factor, 0);
            }
            self.representation =
                Integer::from_sign_magnitude(sign, std::mem::take(limbs)).representation;
        } else {
            *self = self.multiply(other, run)?;
        }
        Ok(())
    }

    /// Add two owned integers, reusing the larger magnitude's buffer.
    pub fn add_owned(mut self, mut other: Self) -> Self {
        if let (Representation::Small(a), Representation::Small(b)) =
            (&self.representation, &other.representation)
        {
            return Self::from_i128(i128::from(*a) + i128::from(*b));
        }
        let mut a = [0];
        let mut b = [0];
        if magnitude::is_less(magnitude::compare(self.words(&mut a), other.words(&mut b))) {
            std::mem::swap(&mut self, &mut other);
        }
        let other_negative = other.is_negative();
        let Representation::Big {
            negative,
            mut limbs,
        } = self.representation
        else {
            return self.add(&other);
        };
        let words = other.words(&mut b);
        if negative == other_negative {
            let mut carry = false;
            for (slot, word) in limbs.iter_mut().zip(words) {
                let (sum, c1) = slot.overflowing_add(*word);
                let (sum, c2) = sum.overflowing_add(u64::from(carry));
                *slot = sum;
                carry = c1 || c2;
            }
            if carry {
                for slot in &mut limbs[words.len()..] {
                    (*slot, carry) = slot.overflowing_add(1);
                    if !carry {
                        break;
                    }
                }
                if carry {
                    limbs.push(1);
                }
            }
        } else {
            let mut borrow = false;
            for (slot, word) in limbs.iter_mut().zip(words) {
                let (diff, b1) = slot.overflowing_sub(*word);
                let (diff, b2) = diff.overflowing_sub(u64::from(borrow));
                *slot = diff;
                borrow = b1 || b2;
            }
            if borrow {
                for slot in &mut limbs[words.len()..] {
                    (*slot, borrow) = slot.overflowing_sub(1);
                    if !borrow {
                        break;
                    }
                }
                debug_assert!(!borrow);
            }
        }
        Self::from_sign_magnitude(negative, limbs)
    }
}

/// Add or subtract a magnitude product in place, wrapping only into the
/// spare sign word. `out` is longer than either product's maximum span.
fn accumulate_product<const SUBTRACT: bool>(out: &mut [u64], a: &[u64], b: &[u64]) {
    let (short, long) = if a.len() <= b.len() { (a, b) } else { (b, a) };
    for (i, &factor) in short.iter().enumerate() {
        let mut carry = 0_u64;
        let (row, tail) = out[i..].split_at_mut(long.len());
        for (slot, &word) in row.iter_mut().zip(long) {
            let product = u128::from(factor) * u128::from(word) + u128::from(carry);
            if SUBTRACT {
                let (difference, borrow) = slot.overflowing_sub(product as u64);
                *slot = difference;
                // A maximal high word implies a zero low word, which
                // cannot borrow, so the carry fits in one word.
                carry = (product >> 64) as u64 + u64::from(borrow);
            } else {
                let product = product + u128::from(*slot);
                *slot = product as u64;
                carry = (product >> 64) as u64;
            }
        }
        for slot in tail {
            if carry == 0 {
                break;
            }
            let (result, next) = if SUBTRACT {
                slot.overflowing_sub(carry)
            } else {
                slot.overflowing_add(carry)
            };
            *slot = result;
            carry = u64::from(next);
        }
    }
}

/// Repeated exact division by the same integer. The odd part and the inverse
/// of its low word are prepared once; arbitrary inputs are checked for exactness.
pub struct ExactDivisor {
    negative: bool,
    twos: u64,
    odd: Integer,
    inverse: u64,
    remainder: Vec<u64>,
}

impl ExactDivisor {
    /// Returns `None` for a zero divisor.
    pub fn new(divisor: &Integer) -> Option<Self> {
        if divisor.is_zero() {
            return None;
        }
        let twos = divisor.trailing_zero_bits();
        let odd = divisor.shift_right_toward_zero(twos);
        let low = odd.words(&mut [0])[0];
        let mut inverse = 1_u64;
        for _ in 0..6 {
            inverse = inverse.wrapping_mul(2_u64.wrapping_sub(low.wrapping_mul(inverse)));
        }
        Some(Self {
            negative: divisor.is_negative(),
            twos,
            odd,
            inverse,
            remainder: Vec::new(),
        })
    }

    /// Returns the signed quotient when the dividend is an exact multiple.
    pub fn quotient(
        &mut self,
        dividend: &Integer,
        run: &Run,
    ) -> Result<Option<Integer>, Interrupt> {
        if dividend.is_zero() {
            return Ok(Some(Integer::ZERO));
        }
        if dividend.magnitude_has_bits_below(self.twos) {
            return Ok(None);
        }
        let mut small = [0];
        let divisor = self.odd.words(&mut small);
        let mut value_word = [0];
        let value = dividend.words(&mut value_word);
        let negative = self.negative != dividend.is_negative();
        if divisor == [1] {
            return Ok(Some(Integer::from_sign_magnitude(
                negative,
                magnitude::shift_right(value, self.twos),
            )));
        }
        if self.twos == 0 {
            self.remainder.clear();
            self.remainder.extend_from_slice(value);
        } else {
            self.remainder = magnitude::shift_right(value, self.twos);
        }
        let remainder = &mut self.remainder;
        if remainder.len() < divisor.len() {
            return Ok(None);
        }
        let quotient_words = 1 + remainder.len() - divisor.len();
        let steps_per_check = 1 + 16384 / divisor.len();
        remainder.push(0);
        for i in 0..quotient_words {
            if i.is_multiple_of(steps_per_check) {
                run.check()?;
            }
            // Once lower words have been cancelled, the next word uniquely
            // fixes a quotient digit modulo 2^64.
            let q = remainder[i].wrapping_mul(self.inverse);
            let mut carry = 0_u64;
            for (slot, &d) in remainder[i..i + divisor.len()].iter_mut().zip(divisor) {
                let product = u128::from(q) * u128::from(d) + u128::from(carry);
                let (word, borrowed) = slot.overflowing_sub(product as u64);
                *slot = word;
                carry = (product >> 64) as u64 + u64::from(borrowed);
            }
            debug_assert_eq!(remainder[i], 0);
            let mut at = i + divisor.len();
            let (word, mut borrowed) = remainder[at].overflowing_sub(carry);
            remainder[at] = word;
            while borrowed {
                at += 1;
                let Some(slot) = remainder.get_mut(at) else {
                    return Ok(None);
                };
                (*slot, borrowed) = slot.overflowing_sub(1);
            }
            // The cancelled words will not be read by higher digits again.
            remainder[i] = q;
        }
        if remainder[quotient_words..].iter().any(|&limb| limb != 0) {
            return Ok(None);
        }
        Ok(Some(Integer::from_sign_magnitude(
            negative,
            remainder[..quotient_words].to_vec(),
        )))
    }
}
