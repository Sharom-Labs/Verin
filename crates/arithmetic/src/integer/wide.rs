//! Balanced wide products for numeric runtime callers; the extracted
//! arithmetic reference remains available through `Integer::multiply`.

use verin_execution::{Interrupt, Run};

use super::Integer;

mod base;
mod division;
mod fft;
mod high;
mod toom;
mod transform;

const TOOM4_LIMBS: usize = 360;
const ASYMMETRIC_LIMBS: usize = 135;

// Five Toom evaluations pay for themselves only on sufficiently large,
// reasonably balanced operands. Shorter products keep their old path.
const TOOM_LIMBS: usize = 160;
const WIDE_LIMBS: usize = 32;

impl Integer {
    /// A cancellable exact product tuned for wide numerical computations.
    /// The result (including signs and zero) agrees with [`Self::multiply`].
    #[doc(hidden)]
    pub fn multiply_wide(&self, other: &Self, run: &Run) -> Result<Self, Interrupt> {
        multiply(self, other, run)
    }

    /// Exact floor division using a divide-and-conquer kernel for wide
    /// nonnegative dividends and positive divisors. Other shapes use the
    /// reference division, including its sign and zero semantics.
    #[doc(hidden)]
    pub fn divide_floor_wide(
        &self,
        divisor: &Self,
        run: &Run,
    ) -> Result<(Self, Self), crate::ArithmeticError> {
        division::divide(self, divisor, run)
    }

    /// Truncated scaled product, within two units of `self * other / 2^bits`.
    /// Any additional error is toward zero. This is not exact integer division.
    #[doc(hidden)]
    pub fn multiply_wide_high(
        &self,
        other: &Self,
        bits: u64,
        run: &Run,
    ) -> Result<Self, Interrupt> {
        high::multiply(self, other, bits, run)
    }
}

fn multiply(a: &Integer, b: &Integer, run: &Run) -> Result<Integer, Interrupt> {
    let mut left_word = [0];
    let mut right_word = [0];
    let left = a.words(&mut left_word);
    let right = b.words(&mut right_word);
    let aw = left.len();
    let bw = right.len();
    let long = aw.max(bw);
    let short = aw.min(bw);
    if short < WIDE_LIMBS || Integer::prefers_native_product(short, long, run) {
        return a.multiply(b, run);
    }
    let negative = a.is_negative() != b.is_negative();
    let square = std::ptr::eq(a, b);
    let (big, small, short_value) = if aw >= bw {
        (left, right, b)
    } else {
        (right, left, a)
    };
    let magnitude = if short < ASYMMETRIC_LIMBS {
        small_product(big, small, square, run)?
    } else {
        wide_product(big, small, short_value, square, run)?
    };
    Ok(Integer::from_sign_magnitude(negative, magnitude))
}

fn small_product(a: &[u64], b: &[u64], square: bool, run: &Run) -> Result<Vec<u64>, Interrupt> {
    if square {
        base::square(a, run)
    } else {
        base::multiply(a, b, run)
    }
}

#[inline(never)]
fn wide_product(
    big: &[u64],
    small: &[u64],
    short_value: &Integer,
    square: bool,
    run: &Run,
) -> Result<Vec<u64>, Interrupt> {
    let long = big.len();
    let short = small.len();
    if cfg!(any(target_arch = "aarch64", target_feature = "fma"))
        && short >= 720
        && long <= short + short / 2
        && let Some(layout) = fft::layout(long, short)
    {
        // Padding to the next order is close to a doubling in cost.
        // The lower thresholds for products account for the small,
        // specialized squaring routines used by the fallback.
        let minimum = match (layout.order, square) {
            (4096, _) => 720,
            (8192, false) => 1080,
            (8192, true) => 1152,
            (16384, false) => 2000,
            (16384, true) => 2100,
            (32768, _) => 3550,
            (65536, _) => 6500,
            (131072, _) => 12500,
            (_, _) => 26_000,
        };
        if short >= minimum
            && let Some(result) = fft::multiply(big, small, square, layout, run)?
        {
            return Ok(result);
        }
    }
    if short >= 2800
        && long <= short * 4 / 3
        && let Some(layout @ (_, order)) = transform::layout(long, short)
    {
        // A power-of-two jump can almost double the cost. Stay with
        // Toom until the larger transform is sufficiently occupied.
        let minimum = match order {
            ..=16_384 => 2800,
            32_768 => 4650,
            65_536 => 7550,
            _ => order / 12,
        };
        if short >= minimum {
            return transform::multiply(big, small, square, layout, run);
        }
    }
    if short >= TOOM4_LIMBS {
        let width = long.div_ceil(4);
        if short > 3 * width {
            return toom::four_by_four(big, small, width, square, run);
        }
    }
    let n = long.div_ceil(3);
    if long >= short * 7 / 4 && long <= short * 9 / 4 {
        let width = long.div_ceil(4).max(short.div_ceil(2));
        if long > 3 * width && short > width {
            return toom::four_by_two(big, small, width, run);
        }
    } else if short >= 220 && short <= 2 * n && long < short * 7 / 4 {
        return toom::three_by_two(big, small, n, run);
    }
    if short >= TOOM_LIMBS && long / 2 >= short {
        // For a lopsided input, full-size blocks use balanced products.
        let mut out = vec![0; long + short];
        for (i, piece) in big.chunks(short).enumerate() {
            run.check()?;
            let p = multiply(
                &Integer::from_sign_and_limbs(false, piece.to_vec()),
                short_value,
                run,
            )?;
            let mut word = [0];
            base::add_at(&mut out, i * short, p.words(&mut word));
        }
        return Ok(out);
    }
    if short >= TOOM_LIMBS && short > 2 * n {
        return toom::three_by_three(big, small, n, square, run);
    }
    small_product(big, small, square, run)
}

fn shr(x: &Integer, bits: u64) -> Integer {
    x.shift_right_toward_zero(bits)
}
