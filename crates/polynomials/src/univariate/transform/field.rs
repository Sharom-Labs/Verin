//! Prime fields with roots of unity of order `2^32`, for exact transforms.
//!
//! Every prime lies between `2^61` and `2^62`, so four times a residue
//! still fits in a word (Harvey, "Faster arithmetic for number-theoretic
//! transforms", 2014). A product by a fixed factor uses a precomputed
//! quotient (Shoup's method); a product of two varying residues uses
//! Montgomery's reduction.

/// The transforms' largest length is two to this power.
const ROOT_ORDER_LOG: u32 = 32;

/// Primes `c * 2^32 + 1`, the largest below `2^62` in decreasing order,
/// each with an element of order `2^32`.
pub(super) const FIELDS: [(u64, u64); 32] = [
    (4_611_685_941_117_976_577, 69_433_692_538_710_738),
    (4_611_685_692_009_873_409, 3_385_523_647_569_167_919),
    (4_611_685_606_110_527_489, 3_318_345_213_167_893_729),
    (4_611_685_318_347_718_657, 1_987_246_491_706_964_068),
    (4_611_685_232_448_372_737, 822_924_968_455_585_315),
    (4_611_685_219_563_470_849, 2_469_127_682_168_071_965),
    (4_611_685_125_074_190_337, 1_285_830_752_081_625_251),
    (4_611_685_090_714_451_969, 183_752_203_409_188_909),
    (4_611_685_039_174_844_417, 1_921_765_219_434_798_347),
    (4_611_685_021_994_975_233, 1_227_545_647_024_351_629),
    (4_611_684_738_527_133_697, 1_419_625_767_280_555_753),
    (4_611_684_691_282_493_441, 2_333_496_873_055_744_784),
    (4_611_684_674_102_624_257, 1_412_740_095_042_473_410),
    (4_611_684_609_678_114_817, 1_744_787_301_615_277_891),
    (4_611_684_588_203_278_337, 1_892_334_733_857_228_946),
    (4_611_684_274_670_665_729, 1_097_498_912_578_000_954),
    (4_611_684_098_577_006_593, 4_072_886_070_187_700_477),
    (4_611_683_789_339_361_281, 694_260_992_632_473_271),
    (4_611_683_647_605_440_513, 2_937_129_682_549_285_438),
    (4_611_683_643_310_473_217, 733_902_892_705_309_265),
    (4_611_683_578_885_963_777, 2_814_492_735_415_149_199),
    (4_611_683_557_411_127_297, 4_469_113_545_505_019_407),
    (4_611_683_437_152_043_009, 802_260_124_231_727_687),
    (4_611_683_282_533_220_353, 1_364_591_620_262_808_040),
    (4_611_683_157_979_168_769, 3_170_439_535_044_416_886),
    (4_611_682_913_166_032_897, 467_562_035_637_133_407),
    (4_611_682_857_331_458_049, 2_897_245_213_038_952_993),
    (4_611_682_702_712_635_393, 1_483_006_352_426_807_317),
    (4_611_682_681_237_798_913, 2_441_845_749_430_210_104),
    (4_611_682_591_043_485_697, 4_205_508_554_796_425_389),
    (4_611_682_483_669_303_297, 1_706_969_373_386_532_637),
    (4_611_682_165_841_723_393, 3_200_581_903_816_233_914),
];

/// Every prime of [`FIELDS`] exceeds `2^62 - 2^50`. So the product of the
/// first `k` exceeds `2^(62 k - 1)`.
pub(super) const PRIME_BITS: u64 = 62;

// In a ring where `w^(n/2) = -1` and `n` is a power of two, the powers of
// `w^i` over a whole period cancel in pairs for each `0 < i < n`. That,
// with an odd modulus, is all that a transform of length `n` needs. The
// inequality of the primes and their primality matter only for the Chinese
// remainder theorem (pairwise coprimality) and for use as a field.
const _: () = {
    let mut index = 0;
    while index < FIELDS.len() {
        let (prime, root) = FIELDS[index];
        assert!(prime < 1 << PRIME_BITS && prime > (1 << PRIME_BITS) - (1 << 50));
        assert!((prime - 1).is_multiple_of(1 << ROOT_ORDER_LOG));
        let mut value = root as u128;
        let mut step = 1;
        while step < ROOT_ORDER_LOG {
            value = value * value % prime as u128;
            step += 1;
        }
        assert!(value == (prime - 1) as u128);
        index += 1;
    }
};

/// A factor with its scaled quotient `floor(value * 2^64 / p)`.
#[derive(Clone, Copy)]
pub(super) struct Factor {
    value: u64,
    quotient: u64,
}

impl Factor {
    #[inline]
    pub(super) fn value(self) -> u64 {
        self.value
    }
}

/// Arithmetic modulo one prime of [`FIELDS`].
#[derive(Clone, Copy)]
pub(super) struct Field {
    pub(super) prime: u64,
    root: u64,
    /// `p^-1 mod 2^64`.
    inverse: u64,
    /// `2^128 mod p`.
    radix_squared: u64,
}

impl Field {
    /// The field of `FIELDS[index]`.
    pub(super) fn new(index: usize) -> Field {
        let (prime, root) = FIELDS[index];
        // Newton's iteration doubles the number of correct low bits; an odd
        // number is its own inverse modulo 8.
        let mut inverse = prime;
        for _ in 0..5 {
            inverse = inverse.wrapping_mul(2u64.wrapping_sub(prime.wrapping_mul(inverse)));
        }
        let radix = (1u128 << 64) % u128::from(prime);
        Field {
            prime,
            root,
            inverse,
            radix_squared: (radix * radix % u128::from(prime)) as u64,
        }
    }

    /// The field whose prime is `modulus`, if the table has it.
    pub(super) fn with_prime(modulus: u64) -> Option<Field> {
        FIELDS
            .iter()
            .position(|&(prime, _)| prime == modulus)
            .map(Field::new)
    }

    /// `value * 2^-64 mod p`, reduced, for `value < 2^64 p`.
    #[inline]
    fn reduce(&self, value: u128) -> u64 {
        let low = (value as u64).wrapping_mul(self.inverse);
        let high = (value >> 64) as u64;
        // `low * p` agrees with `value` in the low word, so the difference
        // of the high words is exact and lies strictly between -p and p.
        let subtrahend = ((u128::from(low) * u128::from(self.prime)) >> 64) as u64;
        if high >= subtrahend {
            high - subtrahend
        } else {
            high + self.prime - subtrahend
        }
    }

    /// `left * right * 2^-64 mod p`, reduced, for `left < p`, `right < 4p`.
    #[inline]
    pub(super) fn product_over_radix(&self, left: u64, right: u64) -> u64 {
        self.reduce(u128::from(left) * u128::from(right))
    }

    /// Precomputes multiplication by the residue `value`.
    #[inline]
    pub(super) fn factor(&self, value: u64) -> Factor {
        // value * 2^64 = quotient * p + remainder; modulo 2^64 this
        // determines the quotient, which is below 2^64.
        let remainder = self.reduce(u128::from(value) * u128::from(self.radix_squared));
        Factor {
            value,
            quotient: remainder.wrapping_neg().wrapping_mul(self.inverse),
        }
    }

    /// A residue of `factor * value` below `2p`, for any word `value`.
    #[inline]
    pub(super) fn scale_lazy(&self, factor: Factor, value: u64) -> u64 {
        let quotient = ((u128::from(factor.quotient) * u128::from(value)) >> 64) as u64;
        factor
            .value
            .wrapping_mul(value)
            .wrapping_sub(quotient.wrapping_mul(self.prime))
    }

    /// `factor * value mod p`, for any word `value`.
    #[inline]
    pub(super) fn scale(&self, factor: Factor, value: u64) -> u64 {
        let value = self.scale_lazy(factor, value);
        value.min(value.wrapping_sub(self.prime))
    }

    /// The reduced residue of a value below `4p`.
    #[inline]
    pub(super) fn normalize(&self, value: u64) -> u64 {
        let value = value.min(value.wrapping_sub(2 * self.prime));
        value.min(value.wrapping_sub(self.prime))
    }

    /// An element of order `2^log`, the square of the one of order
    /// `2^(log + 1)`.
    pub(super) fn root_of_order(&self, log: u32) -> u64 {
        debug_assert!(log <= ROOT_ORDER_LOG);
        let mut value = self.root;
        for _ in log..ROOT_ORDER_LOG {
            value = self.scale(self.factor(value), value);
        }
        value
    }

    /// `2^64 / 2^log mod p`: undoes both the radix a pointwise product
    /// carries and the length of a transform.
    pub(super) fn transform_norm(&self, log: u32) -> Factor {
        // 2^log * (p - 1) / 2^log = -1.
        let inverse_length = self.prime - ((self.prime - 1) >> log);
        // The reduction divides 2^128 / 2^log by 2^64.
        self.factor(self.product_over_radix(inverse_length, self.radix_squared))
    }
}
