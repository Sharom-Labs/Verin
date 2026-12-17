//! Montgomery multiplication modulo an odd `u64` (R = 2^64).

/// Precomputed constants for an odd modulus `n`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Montgomery {
    modulus: u64,
    /// `n^-1 mod 2^64`.
    inverse: u64,
    /// `R mod n`, the Montgomery form of 1.
    one: u64,
    /// `R^2 mod n`, for converting into Montgomery form.
    r_squared: u64,
}

impl Montgomery {
    /// `modulus` must be odd.
    pub(crate) fn new(modulus: u64) -> Montgomery {
        debug_assert!(modulus % 2 == 1);
        // Newton's iteration doubles the correct low bits each step:
        // n * n ≡ 1 mod 8 gives 3 bits, five steps give 96 ≥ 64.
        let mut inverse = modulus;
        let mut step = 0;
        while step < 5 {
            inverse = inverse.wrapping_mul(2u64.wrapping_sub(modulus.wrapping_mul(inverse)));
            step += 1;
        }
        let modulus_wide = modulus as u128;
        let one = ((1u128 << 64) % modulus_wide) as u64;
        let r_squared = ((one as u128 * one as u128) % modulus_wide) as u64;
        Montgomery {
            modulus,
            inverse,
            one,
            r_squared,
        }
    }

    /// `value * R^-1 mod n` for `value < n * R`. Because
    /// `m = low(value) * n^-1` makes `m * n` agree with `value` in the low
    /// word, the difference of the high words is exact and lies in `(-n, n)`.
    fn reduce(&self, value: u128) -> u64 {
        let low = value as u64;
        let high = (value >> 64) as u64;
        let m = low.wrapping_mul(self.inverse);
        let product_high = ((m as u128 * self.modulus as u128) >> 64) as u64;
        if high >= product_high {
            high - product_high
        } else {
            high.wrapping_sub(product_high).wrapping_add(self.modulus)
        }
    }

    pub(crate) fn one(&self) -> u64 {
        self.one
    }

    pub(crate) fn encode(&self, value: u64) -> u64 {
        self.reduce((value % self.modulus) as u128 * self.r_squared as u128)
    }

    pub(crate) fn decode(&self, value: u64) -> u64 {
        self.reduce(value as u128)
    }

    /// Product of two values in Montgomery form.
    pub(crate) fn multiply(&self, left: u64, right: u64) -> u64 {
        self.reduce(left as u128 * right as u128)
    }

    pub(crate) fn add(&self, left: u64, right: u64) -> u64 {
        let sum = left as u128 + right as u128;
        if sum >= self.modulus as u128 {
            (sum - self.modulus as u128) as u64
        } else {
            sum as u64
        }
    }

    pub(crate) fn subtract(&self, left: u64, right: u64) -> u64 {
        if left >= right {
            left - right
        } else {
            self.modulus - right + left
        }
    }

    /// Power of a value in Montgomery form, staying in Montgomery form.
    pub(crate) fn power_form(&self, base: u64, exponent: u64) -> u64 {
        let mut result = self.one;
        let mut square = base;
        let mut remaining = exponent;
        while remaining > 0 {
            if remaining % 2 == 1 {
                result = self.multiply(result, square);
            }
            square = self.multiply(square, square);
            remaining /= 2;
        }
        result
    }

    /// `base^exponent mod n` on ordinary residues.
    pub(crate) fn power(&self, base: u64, exponent: u64) -> u64 {
        self.decode(self.power_form(self.encode(base), exponent))
    }
}
