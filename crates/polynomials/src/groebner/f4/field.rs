//! Arithmetic modulo a word-size prime, with delayed reduction: an
//! accumulator stays below `p^2`, so a row of the matrix takes many
//! multiples of other rows before a division by `p`.

use std::fmt::Debug;

use verin_number_theory::Modulus;

pub(super) trait Field: Copy {
    type Coefficient: Copy + PartialEq + Debug;
    type Accumulator: Copy + Default;

    /// How many residues an element has.
    const LANES: usize;

    /// From a residue below the prime.
    fn element(self, residue: u64) -> Self::Coefficient;

    fn load(self, coefficient: Self::Coefficient) -> Self::Accumulator;

    /// `accumulator - factor * coefficient`.
    fn subtract_product(
        self,
        accumulator: Self::Accumulator,
        factor: Self::Coefficient,
        coefficient: Self::Coefficient,
    ) -> Self::Accumulator;

    /// The residue, or `None` for zero.
    fn reduce(self, accumulator: Self::Accumulator) -> Option<Self::Coefficient>;

    fn multiply(self, left: Self::Coefficient, right: Self::Coefficient) -> Self::Coefficient;

    /// The inverse, `None` if there is none. For several fields at once it is
    /// always there, and zero in the fields where the element has none.
    fn inverse(self, value: Self::Coefficient) -> Option<Self::Coefficient>;

    /// Whether the element is 1, for several fields at once in each of them.
    /// A product with an [`inverse`](Field::inverse) is, if that was one.
    fn is_one(self, value: Self::Coefficient) -> bool {
        value == self.element(1)
    }
}

macro_rules! prime_field {
    ($(#[$documentation:meta])* $name:ident, $coefficient:ty, $accumulator:ty) => {
        $(#[$documentation])*
        #[derive(Clone, Copy)]
        pub(super) struct $name {
            modulus: Modulus,
            prime: $accumulator,
            square: $accumulator,
        }

        impl $name {
            /// The negative of a residue.
            #[allow(dead_code)]
            pub(super) fn negate(self, value: $coefficient) -> $coefficient {
                self.modulus.negate(u64::from(value)) as $coefficient
            }

            pub(super) fn new(modulus: Modulus) -> $name {
                let prime = <$accumulator>::from(modulus.value());
                $name {
                    modulus,
                    prime,
                    square: prime * prime,
                }
            }
        }

        impl Field for $name {
            type Coefficient = $coefficient;
            type Accumulator = $accumulator;

            const LANES: usize = 1;

            fn element(self, residue: u64) -> $coefficient {
                residue as $coefficient
            }

            #[inline(always)]
            fn load(self, coefficient: $coefficient) -> $accumulator {
                <$accumulator>::from(coefficient)
            }

            #[inline(always)]
            fn subtract_product(
                self,
                accumulator: $accumulator,
                factor: $coefficient,
                coefficient: $coefficient,
            ) -> $accumulator {
                let product = <$accumulator>::from(factor) * <$accumulator>::from(coefficient);
                let (difference, below) = accumulator.overflowing_sub(product);
                if below {
                    difference.wrapping_add(self.square)
                } else {
                    difference
                }
            }

            #[inline(always)]
            fn reduce(self, accumulator: $accumulator) -> Option<$coefficient> {
                if accumulator == 0 {
                    return None;
                }
                let residue = (accumulator % self.prime) as $coefficient;
                (residue != 0).then_some(residue)
            }

            #[inline(always)]
            fn multiply(self, left: $coefficient, right: $coefficient) -> $coefficient {
                let product = <$accumulator>::from(left) * <$accumulator>::from(right);
                (product % self.prime) as $coefficient
            }

            fn inverse(self, value: $coefficient) -> Option<$coefficient> {
                let inverse = self.modulus.inverse(u64::from(value))?;
                Some(inverse as $coefficient)
            }
        }
    };
}

prime_field!(
    /// The integers modulo `p < 2^32`.
    HalfWord,
    u32,
    u64
);
prime_field!(
    /// The integers modulo `p < 2^64`.
    Word,
    u64,
    u128
);

/// `L` prime fields at once, for primes below `2^32`. An element is zero
/// where it is zero in each of them.
#[derive(Clone, Copy)]
pub(super) struct Lanes<const L: usize> {
    fields: [HalfWord; L],
}

impl<const L: usize> Lanes<L> {
    pub(super) fn new(moduli: [Modulus; L]) -> Lanes<L> {
        Lanes {
            fields: moduli.map(HalfWord::new),
        }
    }

    #[inline(always)]
    fn map<T>(self, f: impl Fn(HalfWord, usize) -> T) -> [T; L] {
        std::array::from_fn(|lane| f(self.fields[lane], lane))
    }

    /// The negative of an element.
    pub(super) fn negate(self, value: [u32; L]) -> [u32; L] {
        self.map(|field, lane| field.negate(value[lane]))
    }
}

/// An array of any length with a default value, which plain arrays lack.
#[derive(Clone, Copy)]
pub(super) struct Accumulators<const L: usize>([u64; L]);

impl<const L: usize> Default for Accumulators<L> {
    fn default() -> Self {
        Accumulators([0; L])
    }
}

impl<const L: usize> Field for Lanes<L> {
    type Coefficient = [u32; L];
    type Accumulator = Accumulators<L>;

    const LANES: usize = L;

    fn element(self, residue: u64) -> [u32; L] {
        [residue as u32; L]
    }

    #[inline(always)]
    fn load(self, coefficient: [u32; L]) -> Accumulators<L> {
        Accumulators(coefficient.map(u64::from))
    }

    #[inline(always)]
    fn subtract_product(
        self,
        accumulator: Accumulators<L>,
        factor: [u32; L],
        coefficient: [u32; L],
    ) -> Accumulators<L> {
        Accumulators(self.map(|field, lane| {
            field.subtract_product(accumulator.0[lane], factor[lane], coefficient[lane])
        }))
    }

    #[inline(always)]
    fn reduce(self, accumulator: Accumulators<L>) -> Option<[u32; L]> {
        if accumulator.0 == [0; L] {
            return None;
        }
        let residues = self.map(|field, lane| field.reduce(accumulator.0[lane]).unwrap_or(0));
        (residues != [0; L]).then_some(residues)
    }

    #[inline(always)]
    fn multiply(self, left: [u32; L], right: [u32; L]) -> [u32; L] {
        self.map(|field, lane| field.multiply(left[lane], right[lane]))
    }

    fn inverse(self, value: [u32; L]) -> Option<[u32; L]> {
        Some(self.map(|field, lane| field.inverse(value[lane]).unwrap_or(0)))
    }
}
