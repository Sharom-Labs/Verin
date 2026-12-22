use verin_arithmetic::Integer;
use verin_number_theory::Modulus;

pub(in crate::groebner) struct Field {
    pub(in crate::groebner) modulus: Modulus,
    reciprocal: u64,
}

impl Field {
    pub(in crate::groebner) fn new(p: u64) -> Self {
        Self::from_modulus(Modulus::new(p).expect("prime"))
    }

    pub(in crate::groebner) fn from_modulus(modulus: Modulus) -> Self {
        let p = modulus.value();
        debug_assert!((2..1 << 31).contains(&p));
        Self {
            modulus,
            reciprocal: ((1u128 << 64) / u128::from(p)) as u64,
        }
    }

    /// With a rounded-down reciprocal, the quotient is exact or one low
    /// for any unsigned word. One subtraction corrects the remainder.
    #[inline]
    pub(in crate::groebner) fn reduce(&self, value: u64) -> u64 {
        let p = self.modulus.value();
        let q = ((u128::from(value) * u128::from(self.reciprocal)) >> 64) as u64;
        let r = value - q * p;
        if r < p { r } else { r - p }
    }

    /// `value mod p` for sums of products of residues. Fold the high word
    /// first, then the low word in two 32-bit steps.
    #[inline]
    pub(in crate::groebner) fn reduce_wide(&self, value: u128) -> u64 {
        debug_assert!(value >> 127 == 0);
        let low = value as u64;
        let mut r = self.reduce((value >> 64) as u64);
        r = self.reduce((r << 32) | (low >> 32));
        self.reduce((r << 32) | (low & u64::from(u32::MAX)))
    }

    pub(in crate::groebner) fn residue(&self, value: &Integer) -> u64 {
        let m = self.modulus;
        if let Some(x) = value.to_i64() {
            let r = self.reduce(x.unsigned_abs());
            return if x < 0 { m.negate(r) } else { r };
        }
        let mut r = 0;
        for &limb in value.magnitude_limbs().iter().rev() {
            r = self.reduce((r << 32) | (limb >> 32));
            r = self.reduce((r << 32) | (limb & u64::from(u32::MAX)));
        }
        if value.is_negative() { m.negate(r) } else { r }
    }
}

/// A prime just below 2^61. Folding at bit 61 uses 2^61 == gap mod p;
/// the gap is small enough that two folds and one subtraction suffice
/// for every u128 input, including sums of multiple products.
#[derive(Clone, Copy)]
pub(in crate::groebner) struct WideField {
    pub(in crate::groebner) modulus: Modulus,
    gap: u64,
    odd_inverse: u64,
}

impl WideField {
    pub(in crate::groebner) const BITS: u32 = 61;
    pub(in crate::groebner) const BASE: u64 = 1 << Self::BITS;
    pub(in crate::groebner) const MAX_GAP: u64 = 1 << 24;
    const MASK: u128 = (Self::BASE as u128) - 1;

    pub(in crate::groebner) fn new(p: u64) -> Self {
        let gap = Self::BASE - p;
        debug_assert!(gap < Self::MAX_GAP);
        let mut odd_inverse = 1_u64;
        for _ in 0..6 {
            odd_inverse = odd_inverse.wrapping_mul(2_u64.wrapping_sub(p.wrapping_mul(odd_inverse)));
        }
        Self {
            odd_inverse,
            modulus: Modulus::new(p).expect("prime"),
            gap,
        }
    }

    #[inline]
    pub(in crate::groebner) fn reduce(&self, v: u128) -> u64 {
        let v = (v & Self::MASK) + (v >> Self::BITS) * u128::from(self.gap);
        let v = (v & Self::MASK) as u64 + ((v >> Self::BITS) as u64) * self.gap;
        if v >= self.modulus.value() {
            v - self.modulus.value()
        } else {
            v
        }
    }

    #[inline]
    pub(in crate::groebner) fn multiply_add(&self, a: u64, b: u64, c: u64) -> u64 {
        self.reduce(u128::from(a) * u128::from(b) + u128::from(c))
    }

    #[inline]
    pub(in crate::groebner) fn multiply(&self, a: u64, b: u64) -> u64 {
        self.reduce(u128::from(a) * u128::from(b))
    }

    pub(in crate::groebner) fn inverse(&self, value: u64) -> Option<u64> {
        let p = self.modulus.value();
        let (mut a, mut b) = (p, value);
        let (mut x, mut y) = (0_u64, 1_u64);
        while b != 0 {
            let zeros = b.trailing_zeros();
            if zeros != 0 {
                b >>= zeros;
                // Add the unique multiple of p that makes y divisible by
                // 2^zeros before shifting, preserving its residue class.
                let digit =
                    y.wrapping_neg().wrapping_mul(self.odd_inverse) & ((1_u64 << zeros) - 1);
                y = ((u128::from(y) + u128::from(digit) * u128::from(p)) >> zeros) as u64;
            }
            if a > b {
                std::mem::swap(&mut a, &mut b);
                std::mem::swap(&mut x, &mut y);
            }
            b -= a;
            y = self.modulus.subtract(y, x);
        }
        (a == 1).then_some(x)
    }

    pub(in crate::groebner) fn residue(&self, value: &Integer) -> u64 {
        let m = self.modulus;
        if let Some(x) = value.to_i64() {
            let r = self.reduce(u128::from(x.unsigned_abs()));
            return if x < 0 { m.negate(r) } else { r };
        }
        let mut r = 0;
        for &limb in value.magnitude_limbs().iter().rev() {
            r = self.reduce((u128::from(r) << 64) | u128::from(limb));
        }
        if value.is_negative() { m.negate(r) } else { r }
    }
}
