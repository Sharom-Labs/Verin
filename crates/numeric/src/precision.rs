use std::borrow::Cow;
use std::cmp::Ordering;

use verin_arithmetic::{Ball, Dyadic, Integer, Rational};
use verin_kernel::{Ctx, Error, ErrorKind, Value};

use crate::invalid;

/// The existing elementary-function enclosure hooks accept at most this many bits.
pub(crate) const MAXIMUM: u64 = 100_000;

pub(crate) fn not_reached(message: &str) -> Error {
    Error::new(ErrorKind::PrecisionNotReached, message)
}

pub(crate) struct Precision {
    pub(crate) bits: u64,
    pub(crate) decimal: Option<DecimalPrecision>,
}

impl Precision {
    pub(crate) fn digits(&self) -> Option<u32> {
        self.decimal.as_ref().map(|d| d.digits)
    }

    pub(crate) fn of(ctx: &Ctx<'_>, digits: &Value, bits: &Value) -> Result<Self, Error> {
        let read = |name, value: &Value| match value {
            Value::Nothing => Ok(None),
            Value::Integer(number) => match number.to_i64() {
                Some(n) if n > 0 => Ok(Some(n as u64)),
                Some(_) => Err(invalid(name, "precision must be positive")),
                None if number.signum() < 0 => Err(invalid(name, "precision must be positive")),
                None => Err(not_reached(
                    "the requested precision exceeds the supported range",
                )),
            },
            _ => Err(invalid(name, "precision must be an integer")),
        };
        if !matches!(digits, Value::Nothing) && !matches!(bits, Value::Nothing) {
            return Err(invalid("digits", "give digits or bits, not both"));
        }
        let digits = read("digits", digits)?;
        let bits = read("bits", bits)?;
        let (bits, decimal) = if let Some(digits) = digits {
            // 10^n needs more than 3n bits. Bound the integer before building it.
            if digits > MAXIMUM / 3 {
                return Err(not_reached(
                    "the requested precision exceeds the supported range",
                ));
            }
            let digits = digits as u32;
            let (length, five) = if let Some(length) = crate::decimal_powers::bit_length(digits) {
                (length, None)
            } else {
                let five = power_of_five(ctx, digits)?;
                (five.bit_length(), Some(five))
            };
            // The other factor of 10^digits just shifts the bits.
            let bits = length + u64::from(digits);
            (bits, Some(DecimalPrecision { digits, five, bits }))
        } else {
            (
                bits.unwrap_or(u64::from(ctx.settings().precision_bits)),
                None,
            )
        };
        if !(1..=MAXIMUM).contains(&bits) {
            return Err(not_reached(
                "the requested precision exceeds the supported range",
            ));
        }
        Ok(Self { bits, decimal })
    }
}

const POWERS_OF_TEN: [i128; 39] = {
    let mut values = [1; 39];
    let mut index = 1;
    while index < values.len() {
        values[index] = 10 * values[index - 1];
        index += 1;
    }
    values
};

fn power_of_ten(ctx: &Ctx<'_>, power: u32) -> Result<Integer, Error> {
    if let Some(&small) = POWERS_OF_TEN.get(power as usize) {
        return Ok(Integer::from_i128(small));
    }
    Ok(Integer::from_i64(10).power(power, ctx.run())?)
}

fn power_of_five(ctx: &Ctx<'_>, power: u32) -> Result<Integer, Error> {
    if let Some(&small) = POWERS_OF_TEN.get(power as usize) {
        return Ok(Integer::from_i128(small >> power));
    }
    crate::decimal_powers::power(ctx, power)
}

pub(crate) struct DecimalPrecision {
    digits: u32,
    five: Option<Integer>,
    bits: u64,
}

impl DecimalPrecision {
    /// One exact rounding followed by an exact comparison to the outer
    /// boundary of its rounding cell. Endpoints never pass through a
    /// printed decimal, reduced decimal rational, or binary approximation.
    pub(crate) fn agree(
        &self,
        ctx: &Ctx<'_>,
        ball: &Ball,
        lo: &Dyadic,
        hi: &Dyadic,
    ) -> Result<bool, Error> {
        if lo == hi {
            return Ok(true);
        }
        if lo.signum() != hi.signum() {
            return Ok(false);
        }
        let negative = lo.is_negative();
        let small = if negative { hi.abs() } else { lo.clone() };
        let decade = decimal_decade(ctx, &small)?;
        let grid = decade + 1 - i64::from(self.digits);
        let (compare, even) = if grid < 0 {
            // Scale the centre and radius, not two long endpoints.
            // Multiply by 5^k and absorb the other factor into the binary
            // exponent. On this grid no big-integer quotient is needed.
            let k = grid.unsigned_abs();
            let five = self.five_on_grid(ctx, k as u32)?;
            let midpoint = ball.midpoint();
            let radius = ball.radius();
            let exponent = midpoint.exponent() + k as i64;
            let radius_top = radius.exponent()
                + radius.mantissa().bit_length() as i64
                + five.bit_length() as i64
                + k as i64;
            if radius_top <= -8 && product_away_from_half(midpoint.mantissa(), &five, exponent) {
                return Ok(true);
            }
            let scaled = midpoint.mantissa().abs().multiply(&five, ctx.run())?;
            if away_from_half(&scaled, exponent, radius_top) {
                return Ok(true);
            }
            let e = midpoint.exponent().min(radius.exponent());
            let m = scaled.shift_left((midpoint.exponent() - e) as u64);
            let r = radius
                .mantissa()
                .multiply(&five, ctx.run())?
                .shift_left((radius.exponent() - e) as u64);
            let e = e + k as i64;
            let lower = m.subtract(&r);
            let round = round_power_of_two(&lower, e);
            let (boundary, even) = self.upper_boundary(ctx, round)?;
            let upper = m.add(&r);
            let compare = if e >= -1 {
                upper.shift_left((e + 1) as u64).cmp(&boundary)
            } else {
                upper.cmp(&boundary.shift_left((-e - 1) as u64))
            };
            (compare, even)
        } else {
            let unit = power_of_ten(ctx, grid as u32)?;
            let (n, d) = scaled_ratio(ctx, &small, grid, &unit)?;
            let round = round_ratio(ctx, &n, &d)?;
            let (boundary, even) = self.upper_boundary(ctx, round)?;
            let large = if negative { lo.abs() } else { hi.clone() };
            let (n, d) = scaled_ratio(ctx, &large, grid, &unit)?;
            (
                n.shift_left(1).cmp(&boundary.multiply(&d, ctx.run())?),
                even,
            )
        };
        Ok(compare == Ordering::Less || (compare == Ordering::Equal && even))
    }

    fn five_on_grid(&self, ctx: &Ctx<'_>, power: u32) -> Result<Cow<'_, Integer>, Error> {
        if let Some(five) = &self.five {
            if power == self.digits {
                return Ok(Cow::Borrowed(five));
            }
            if power + 1 == self.digits {
                return Ok(Cow::Owned(
                    five.divide_floor(&Integer::from_i64(5), ctx.run())?.0,
                ));
            }
        }
        Ok(Cow::Owned(power_of_five(ctx, power)?))
    }

    fn upper_boundary(&self, ctx: &Ctx<'_>, rounded: Integer) -> Result<(Integer, bool), Error> {
        if rounded.bit_length() == self.bits
            && rounded
                == self
                    .five_on_grid(ctx, self.digits)?
                    .shift_left(u64::from(self.digits))
        {
            // A carry reaches the next decade. Its upper rounding boundary
            // is half of the *next* quantum, ten times the current quantum.
            let ten = Integer::from_i64(10);
            let last = rounded.divide_floor(&ten, ctx.run())?.0;
            Ok((rounded.shift_left(1).add(&ten), even(&last)))
        } else {
            let boundary = rounded.shift_left(1).add(&Integer::ONE);
            Ok((boundary, even(&rounded)))
        }
    }
}

/// A sufficient rounding proof on the uniform grid. `centre * 2^exponent`
/// is the scaled midpoint and the scaled radius is strictly below
/// `2^radius_top`. Read just the leading eight fractional bits; unless
/// they are in the two bins next to 1/2, the midpoint is at least 2^-8
/// away from a rounding boundary. A carry into the next decade can only
/// widen that last rounding cell. If near a midpoint, use the full
/// endpoint/tie check, including carries and parity.
fn away_from_half(centre: &Integer, exponent: i64, radius_top: i64) -> bool {
    if radius_top > -8 {
        return false;
    }
    if exponent >= 0 {
        return true;
    }
    let fractional = exponent.unsigned_abs();
    let shift = fractional.saturating_sub(8);
    let index = (shift / 64) as usize;
    let offset = shift % 64;
    let window = if let Some(word) = centre.to_i64() {
        if index == 0 {
            (word as u64) >> offset
        } else {
            0
        }
    } else {
        let limbs = centre.magnitude_limbs();
        let mut window = limbs.get(index).copied().unwrap_or(0) >> offset;
        if offset > 56 {
            window |= limbs.get(index + 1).copied().unwrap_or(0) << (64 - offset);
        }
        window
    };
    let fraction = (window << 8u64.saturating_sub(fractional)) as u8;
    fraction != 127 && fraction != 128
}

/// Certify a wide fractional product without building all its limbs.
/// Keep the 64 bits just below the binary point. Rounding each unsigned
/// word product down to this window loses less than one window unit per
/// product (including products entirely below it). Dropping integer bits
/// is exact modulo one. With at most 2^32 products the total truncation
/// is at most 2^-32; allow two bins on either side of the midpoint for
/// this error and the caller's radius of at most 2^-8.
fn product_away_from_half(a: &Integer, b: &Integer, exponent: i64) -> bool {
    if exponent >= 0 {
        return true;
    }
    if a.bit_length() <= 256 || b.bit_length() <= 256 {
        return false;
    }
    let a = a.magnitude_limbs();
    let b = b.magnitude_limbs();
    if (a.len() as u64) * (b.len() as u64) > 1 << 32 {
        return false;
    }
    let window = -exponent - 64;
    // A product for diagonal i+j starts at bit 64(i+j), and
    // occupies at most 128 bits. Only diagonals touching the window
    // can contribute; the others round to zero modulo one.
    let first = (window - 64).div_euclid(64);
    let last = (window + 63).div_euclid(64);
    let mut fraction = 0u64;
    for diagonal in first.max(0)..=last.min((a.len() + b.len() - 2) as i64) {
        let diagonal = diagonal as usize;
        let shift = 64 * diagonal as i64 - window;
        let start = diagonal.saturating_sub(b.len() - 1);
        let end = diagonal.min(a.len() - 1);
        for (&left, &right) in a[start..=end]
            .iter()
            .zip(b[diagonal - end..=diagonal - start].iter().rev())
        {
            let product = u128::from(left) * u128::from(right);
            let part = if shift < 0 {
                (product >> -shift) as u64
            } else {
                (product as u64) << shift
            };
            fraction = fraction.wrapping_add(part);
        }
    }
    !matches!(fraction >> 56, 126..=129)
}

// Selection of the decimal grid is an estimate followed by exact comparison.
// Given the separate endpoint size limit, the signed log estimate is within
// one decade, but correctness does not depend on that bound.
fn decimal_decade(ctx: &Ctx<'_>, value: &Dyadic) -> Result<i64, Error> {
    let binade = value.exponent() + value.mantissa().bit_length() as i64 - 1;
    // These whole binary binades fit in one decimal decade; there is
    // no nearby power of ten to materialize and compare.
    match binade {
        -3..=-1 => return Ok(-1), // [1/8, 1)
        0..=2 => return Ok(0),    // [1, 8)
        _ => {}
    }
    let mut decade = (binade * 30_103).div_euclid(100_000);
    while compare_power(ctx, value, decade)? == Ordering::Less {
        decade -= 1;
    }
    while compare_power(ctx, value, decade + 1)? != Ordering::Less {
        decade += 1;
    }
    Ok(decade)
}

fn compare_power(ctx: &Ctx<'_>, value: &Dyadic, power: i64) -> Result<Ordering, Error> {
    let unit = power_of_ten(ctx, power.unsigned_abs() as u32)?;
    if power >= 0 {
        Ok(value.cmp(&Dyadic::from_integer(&unit)))
    } else {
        let (n, d) = scaled_ratio(ctx, value, power, &unit)?;
        Ok(n.cmp(&d))
    }
}

/// Numerator and denominator of `value / 10^grid` without gcd or conversion.
fn scaled_ratio(
    ctx: &Ctx<'_>,
    value: &Dyadic,
    grid: i64,
    power: &Integer,
) -> Result<(Integer, Integer), Error> {
    let m = value.mantissa();
    let exponent = value.exponent();
    let (mut n, mut d) = if grid < 0 {
        (m.multiply(power, ctx.run())?, Integer::ONE)
    } else {
        (m.clone(), power.clone())
    };
    if exponent < 0 {
        d = d.shift_left(exponent.unsigned_abs());
    } else {
        n = n.shift_left(exponent as u64);
    }
    Ok((n, d))
}

fn even(n: &Integer) -> bool {
    if let Some(n) = n.to_i64() {
        n & 1 == 0
    } else {
        n.magnitude_limbs()[0] & 1 == 0
    }
}

/// Round a nonnegative n * 2^e to an integer, ties to even.
fn round_power_of_two(n: &Integer, e: i64) -> Integer {
    if e >= 0 {
        return n.shift_left(e as u64);
    }
    let shift = e.unsigned_abs();
    let floor = n.shift_right_toward_zero(shift);
    let remainder = n.subtract(&floor.shift_left(shift));
    // The only way to round up is to reach the upper half of this bin.
    if remainder.bit_length() == shift
        && (!even(&floor) || remainder != Integer::ONE.shift_left(shift - 1))
    {
        floor.add(&Integer::ONE)
    } else {
        floor
    }
}

fn round_ratio(ctx: &Ctx<'_>, n: &Integer, d: &Integer) -> Result<Integer, Error> {
    let (mut integer, remainder) = n.divide_floor(d, ctx.run())?;
    let twice = remainder.add(&remainder);
    if twice > *d || (twice == *d && !even(&integer)) {
        integer = integer.add(&Integer::ONE);
    }
    Ok(integer)
}

pub(crate) fn decimal_parts(
    ctx: &Ctx<'_>,
    value: &Rational,
    digits: u32,
) -> Result<(Integer, i64), Error> {
    if value.is_zero() {
        return Ok((Integer::ZERO, 0));
    }
    let positive = value.abs();
    let numerator_digits = positive.numerator().to_decimal().len() as i64;
    let denominator_digits = positive.denominator().to_decimal().len() as i64;
    let ten = Rational::from_integer(Integer::from_i64(10));
    let mut decade = numerator_digits - denominator_digits;
    if positive < ten.power(decade, ctx.run())? {
        decade -= 1;
    }
    let exponent = decade + 1 - i64::from(digits);
    let unit = ten.power(exponent, ctx.run())?;
    let scaled = positive.divide(&unit, ctx.run())?;
    let mut integer = nearest_integer(ctx, &scaled)?;
    if value.signum() < 0 {
        integer = integer.negate();
    }
    Ok((integer, exponent))
}

/// Round a nonnegative rational directly to an integer, ties to even.
pub(crate) fn nearest_integer(ctx: &Ctx<'_>, scaled: &Rational) -> Result<Integer, Error> {
    let (mut integer, remainder) = scaled
        .numerator()
        .divide_floor(scaled.denominator(), ctx.run())?;
    let twice = remainder.add(&remainder);
    let two = Integer::from_i64(2);
    if twice > *scaled.denominator()
        || (twice.cmp(scaled.denominator()) == Ordering::Equal
            && !integer.divide_floor(&two, ctx.run())?.1.is_zero())
    {
        integer = integer.add(&Integer::ONE);
    }
    Ok(integer)
}
