//! Dimensions: products of the seven SI base dimensions with rational
//! exponents (Gaussian charge is M^1/2 L^3/2 T^-1, so integers are not
//! enough).
//!
//! Exponents are kept exactly as twelfths, which covers every exponent the
//! catalogue and ordinary physics produce (halves, thirds, quarters). An
//! exponent that is not a multiple of 1/12, or beyond ±21, raises instead of
//! being rounded: the fact is either exact or absent.

use std::fmt;

use verin_kernel::FactValue;

/// The SI base dimensions, in the SI Brochure's order.
pub const BASE_NAMES: [&str; 7] = [
    "length",
    "mass",
    "time",
    "electric_current",
    "temperature",
    "amount_of_substance",
    "luminous_intensity",
];

/// ISO 80000 dimension symbols, in the same order.
const BASE_SYMBOLS: [&str; 7] = ["L", "M", "T", "I", "Θ", "N", "J"];

/// Exponents are stored as multiples of 1/12.
const DENOMINATOR: i32 = 12;

/// Bits per exponent in a packed fact value: two's complement twelfths.
const FIELD_BITS: u32 = 9;
const FIELD_MASK: u64 = (1 << FIELD_BITS) - 1;
const FIELD_MIN: i32 = -(1 << (FIELD_BITS - 1));
const FIELD_MAX: i32 = (1 << (FIELD_BITS - 1)) - 1;

/// Set in a fact value that marks an offset scale (`celsius`): it has a
/// dimension, but is not a factor, so any arithmetic on it raises.
pub(crate) const OFFSET_FLAG: u64 = 1 << 63;

/// A product of base dimensions with rational exponents.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Dimension {
    twelfths: [i32; 7],
}

impl Dimension {
    pub const DIMENSIONLESS: Dimension = Dimension { twelfths: [0; 7] };

    /// The dimension with these integer exponents, in [`BASE_NAMES`] order.
    pub const fn from_integers(exponents: [i32; 7]) -> Dimension {
        let mut twelfths = [0; 7];
        let mut index = 0;
        while index < 7 {
            twelfths[index] = exponents[index] * DENOMINATOR;
            index += 1;
        }
        Dimension { twelfths }
    }

    /// The base dimension at `index` in [`BASE_NAMES`] order.
    pub const fn base(index: usize) -> Dimension {
        let mut twelfths = [0; 7];
        twelfths[index] = DENOMINATOR;
        Dimension { twelfths }
    }

    pub fn is_dimensionless(self) -> bool {
        self.twelfths == [0; 7]
    }

    /// The exponent of base dimension `index` as a reduced fraction
    /// (numerator, positive denominator).
    pub fn exponent(self, index: usize) -> (i32, i32) {
        let numerator = self.twelfths[index];
        let divisor = greatest_common_divisor(numerator, DENOMINATOR);
        (numerator / divisor, DENOMINATOR / divisor)
    }

    /// The dimension of a product.
    pub fn multiply(self, other: Dimension) -> Dimension {
        let mut twelfths = self.twelfths;
        for (mine, theirs) in twelfths.iter_mut().zip(other.twelfths) {
            *mine += theirs;
        }
        Dimension { twelfths }
    }

    /// The dimension of a quotient.
    pub fn divide(self, other: Dimension) -> Dimension {
        self.multiply(other.power(-1, 1).unwrap_or_default())
    }

    /// The dimension raised to `numerator / denominator`, or `None` when an
    /// exponent would leave the supported twelfths.
    pub fn power(self, numerator: i64, denominator: i64) -> Option<Dimension> {
        if denominator == 0 {
            return None;
        }
        let mut twelfths = [0; 7];
        for (target, &source) in twelfths.iter_mut().zip(&self.twelfths) {
            let product = i64::from(source).checked_mul(numerator)?;
            if product % denominator != 0 {
                return None;
            }
            *target = i32::try_from(product / denominator).ok()?;
        }
        Some(Dimension { twelfths })
    }

    /// The packed fact value, or `None` when an exponent is beyond ±21.
    pub fn to_fact(self) -> Option<FactValue> {
        let mut packed = 0u64;
        for (index, &twelfths) in self.twelfths.iter().enumerate() {
            if !(FIELD_MIN..=FIELD_MAX).contains(&twelfths) {
                return None;
            }
            packed |= ((twelfths as i64 as u64) & FIELD_MASK) << (FIELD_BITS * index as u32);
        }
        Some(FactValue(packed))
    }

    /// Reads a packed fact value (ignoring the offset flag).
    pub fn from_fact(value: FactValue) -> Dimension {
        let mut twelfths = [0; 7];
        for (index, target) in twelfths.iter_mut().enumerate() {
            let field = (value.0 >> (FIELD_BITS * index as u32)) & FIELD_MASK;
            // Sign-extend the field.
            let shift = 64 - FIELD_BITS;
            *target = (((field << shift) as i64) >> shift) as i32;
        }
        Dimension { twelfths }
    }
}

fn greatest_common_divisor(a: i32, b: i32) -> i32 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.max(1)
}

/// `L²·M·T⁻²`, `L^(3/2)`, or `1` for a dimensionless value.
impl fmt::Display for Dimension {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_dimensionless() {
            return f.write_str("1 (dimensionless)");
        }
        let mut first = true;
        for (index, symbol) in BASE_SYMBOLS.iter().enumerate() {
            let (numerator, denominator) = self.exponent(index);
            if numerator == 0 {
                continue;
            }
            if !first {
                f.write_str("·")?;
            }
            first = false;
            f.write_str(symbol)?;
            if denominator != 1 {
                write!(f, "^({numerator}/{denominator})")?;
            } else if numerator != 1 {
                write_superscript(f, numerator)?;
            }
        }
        Ok(())
    }
}

fn write_superscript(f: &mut fmt::Formatter<'_>, value: i32) -> fmt::Result {
    const DIGITS: [char; 10] = ['⁰', '¹', '²', '³', '⁴', '⁵', '⁶', '⁷', '⁸', '⁹'];
    if value < 0 {
        f.write_str("⁻")?;
    }
    for digit in value.unsigned_abs().to_string().bytes() {
        write!(f, "{}", DIGITS[usize::from(digit - b'0')])?;
    }
    Ok(())
}
