//! Non-real roots of a high-degree polynomial from numerical approximations,
//! certified exactly by Gerschgorin discs.
//!
//! For pairwise distinct points `z_1, …, z_n` and `p = c ∏ (x - r_k)` of
//! degree `n`, the Weierstrass corrections `W_i = p(z_i) / (c ∏_{j≠i}
//! (z_i - z_j))` make `A = diag(z) - W 1ᵀ` a matrix whose characteristic
//! polynomial is `p / c` (Lagrange interpolation at the `z_i`). By
//! Gerschgorin's theorem on its rows, a union of `m` discs centered at
//! `z_i - W_i` with radius `(n - 1)|W_i|`, disjoint from the other discs,
//! holds exactly `m` roots. Each such disc lies in the closed disc about
//! `z_i` of radius `n|W_i|`, so when the open squares around those discs
//! are pairwise disjoint, each square holds exactly one root, inside it.
//! A square centered on the real axis holds a real root (with a root it
//! would hold its conjugate). When there are as many such squares as real
//! roots, every other square holds a non-real root, in the upper half-plane
//! if the square lies there.
//!
//! The approximations come from the Aberth–Ehrlich iteration, first in
//! doubles with a separate exponent, then with exact Newton ratios (wide
//! coefficients cancel too much for doubles), and are polished by Newton
//! steps at the dyadic scale. They are never trusted: everything the
//! conclusion rests on is computed exactly in Gaussian integers. A failed
//! check leaves the caller's exact search to decide.

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;

use super::ComplexBox;
use crate::{IntegerPolynomial, PolynomialError};

/// Below this degree the exact quadtree search is cheap enough.
pub(super) const MINIMUM_DEGREE: usize = 12;
const ITERATIONS: usize = 400;
const POLISH_STEPS: usize = 8;
const EXACT_ITERATIONS: usize = 60;
/// Fraction bits of the dyadic points beyond the smallest root's scale.
const FRACTION_BITS: i64 = 72;

/// Isolating boxes of the `upper` roots in the open upper half-plane of a
/// square-free polynomial with `real` real roots, or `None` when the
/// approximations do not certify.
pub(super) fn upper_half_plane(
    polynomial: &IntegerPolynomial,
    real: usize,
    upper: usize,
    run: &Run,
) -> Result<Option<Vec<ComplexBox>>, PolynomialError> {
    let coefficients = polynomial.coefficients();
    let n = coefficients.len() - 1;
    if n < MINIMUM_DEGREE || real + 2 * upper != n {
        return Ok(None);
    }
    let Some(mut points) = approximate(coefficients, run)? else {
        return Ok(None);
    };
    // The `real` approximations nearest the axis (relative to their size)
    // go on it; a misclassified point only makes the check fail.
    let mut order: Vec<usize> = (0..n).collect();
    let tilt = |z: &(f64, f64)| {
        let size = z.0.hypot(z.1);
        if size == 0.0 { 0.0 } else { (z.1 / size).abs() }
    };
    order.sort_by(|&a, &b| tilt(&points[a]).total_cmp(&tilt(&points[b])));
    for &i in &order[..real] {
        points[i].1 = 0.0;
    }
    if points.iter().filter(|z| z.1 > 0.0).count() != upper {
        return Ok(None);
    }
    let smallest = points
        .iter()
        .map(|z| z.0.abs().max(z.1.abs()))
        .filter(|&m| m > 0.0)
        .fold(f64::INFINITY, f64::min);
    let exponent = if smallest.is_finite() {
        smallest.log2().floor() as i64
    } else {
        0
    };
    let bits = (FRACTION_BITS - exponent.min(0)).clamp(FRACTION_BITS, 4096) as u64;
    // Keep the set symmetric: lower points are the conjugates of upper
    // ones, so the exact iteration keeps real points real.
    let mut free: Vec<(f64, f64)> = points.iter().copied().filter(|z| z.1 >= 0.0).collect();
    let lower: Vec<(f64, f64)> = free
        .iter()
        .filter(|z| z.1 > 0.0)
        .map(|z| (z.0, -z.1))
        .collect();
    free.sort_by_key(|z| z.1 > 0.0);
    free.extend(lower);
    let mut points = free;
    if !refine(polynomial, &mut points, real + upper, bits, run)? {
        return Ok(None);
    }
    let mut exact = Vec::with_capacity(n);
    for &(re, im) in &points {
        let (Some(re), Some(im)) = (scaled(re, bits), scaled(im, bits)) else {
            return Ok(None);
        };
        exact.push(polish(polynomial, re, im, bits, run)?);
    }
    let lead = &coefficients[n];
    let mut radii = Vec::with_capacity(n);
    let degree = Integer::from_i64(n as i64);
    for (i, point) in exact.iter().enumerate() {
        run.check()?;
        let value = evaluate(coefficients, point, bits, run)?;
        let mut product = (Integer::ONE, Integer::ZERO);
        for (j, other) in exact.iter().enumerate() {
            if i != j {
                let difference = (point.0.subtract(&other.0), point.1.subtract(&other.1));
                if difference.0.is_zero() && difference.1.is_zero() {
                    return Ok(None);
                }
                product = multiply(&product, &difference, run)?;
            }
        }
        // (n |W_i| 2^bits)^2 = n^2 |P|^2 / (c^2 |Π|^2) < 2^(2e) = U^2.
        let numerator = norm(&value, run)?.multiply(&degree.multiply(&degree, run)?, run)?;
        let denominator = norm(&product, run)?.multiply(&lead.multiply(lead, run)?, run)?;
        let excess = numerator.bit_length() as i64 - denominator.bit_length() as i64 + 1;
        let half = if numerator.is_zero() {
            0
        } else {
            (excess.max(0) as u64).div_ceil(2)
        };
        radii.push(Integer::ONE.shift_left(half));
    }
    for i in 0..n {
        run.check()?;
        for j in i + 1..n {
            let reach = radii[i].add(&radii[j]);
            if exact[i].0.subtract(&exact[j].0).abs() < reach
                && exact[i].1.subtract(&exact[j].1).abs() < reach
            {
                return Ok(None);
            }
        }
    }
    let unit = Integer::ONE.shift_left(bits);
    let mut boxes = Vec::with_capacity(upper);
    for ((re, im), radius) in exact.iter().zip(&radii) {
        if im.signum() <= 0 {
            continue;
        }
        if im.subtract(radius).signum() <= 0 {
            return Ok(None);
        }
        let side = |value: Integer| Rational::new(value, unit.clone(), run);
        boxes.push(ComplexBox {
            real_lower: side(re.subtract(radius))?,
            real_upper: side(re.add(radius))?,
            imaginary_lower: side(im.subtract(radius))?,
            imaginary_upper: side(im.add(radius))?,
        });
    }
    Ok((boxes.len() == upper).then_some(boxes))
}

type GaussianInteger = (Integer, Integer);

/// Aberth–Ehrlich steps whose Newton ratios are exact (integer Horner at
/// the dyadic scale, as the polynomial's coefficients may be too wide for
/// doubles). The first `moving` points are the real and upper ones; the
/// rest are the conjugates of the upper ones and follow them.
fn refine(
    polynomial: &IntegerPolynomial,
    points: &mut [(f64, f64)],
    moving: usize,
    bits: u64,
    run: &Run,
) -> Result<bool, PolynomialError> {
    let n = points.len();
    let upper_start = points[..moving]
        .iter()
        .position(|z| z.1 > 0.0)
        .unwrap_or(moving);
    for _ in 0..EXACT_ITERATIONS {
        run.check()?;
        let mut largest: f64 = 0.0;
        for i in 0..moving {
            let zi = points[i];
            let (Some(re), Some(im)) = (scaled(zi.0, bits), scaled(zi.1, bits)) else {
                return Ok(false);
            };
            let point = super::newton::Point {
                real: re,
                imaginary: im,
                precision: bits,
            };
            let Some((re, im)) = super::newton::step(polynomial, &point, run)? else {
                continue;
            };
            let w = (to_f64(&re, bits), to_f64(&im, bits));
            if w == (0.0, 0.0) {
                continue;
            }
            let Some(step) = aberth_step(points, i, zi, w) else {
                return Ok(false);
            };
            let step = if zi.1 == 0.0 { (step.0, 0.0) } else { step };
            points[i] = (zi.0 - step.0, zi.1 - step.1);
            if i >= upper_start {
                points[moving + i - upper_start] = (points[i].0, -points[i].1);
            }
            let size = points[i].0.hypot(points[i].1).max(f64::MIN_POSITIVE);
            largest = largest.max(step.0.hypot(step.1) / size);
        }
        if largest < 1e-14 {
            return Ok(points.iter().all(|z| z.0.is_finite() && z.1.is_finite()) && n > 0);
        }
    }
    Ok(false)
}

/// The Aberth correction `w / (1 - w Σ_{j≠i} 1/(z_i - z_j))`.
fn aberth_step(
    points: &[(f64, f64)],
    i: usize,
    zi: (f64, f64),
    w: (f64, f64),
) -> Option<(f64, f64)> {
    let mut sum = (0.0, 0.0);
    for (j, &zj) in points.iter().enumerate() {
        if i != j {
            let d = (zi.0 - zj.0, zi.1 - zj.1);
            let m = d.0 * d.0 + d.1 * d.1;
            sum.0 += d.0 / m;
            sum.1 -= d.1 / m;
        }
    }
    let denominator = (
        1.0 - (w.0 * sum.0 - w.1 * sum.1),
        -(w.0 * sum.1 + w.1 * sum.0),
    );
    let m = denominator.0 * denominator.0 + denominator.1 * denominator.1;
    let step = (
        (w.0 * denominator.0 + w.1 * denominator.1) / m,
        (w.1 * denominator.0 - w.0 * denominator.1) / m,
    );
    (step.0.is_finite() && step.1.is_finite()).then_some(step)
}

/// `value / 2^bits` as a double (infinite when out of range).
fn to_f64(value: &Integer, bits: u64) -> f64 {
    let length = value.bit_length() as i64;
    let shift = (length - 62).max(0);
    let top = value
        .shift_right_toward_zero(shift as u64)
        .to_i64()
        .unwrap_or(0) as f64;
    let exponent = shift - bits as i64;
    if exponent < -1000 {
        top * power_of_two(exponent + 1000) * power_of_two(-1000)
    } else {
        top * 2f64.powi(exponent.clamp(-1100, 1100) as i32)
    }
}

/// Newton steps at the final scale from a double-precision start. Real
/// points stay real (the polynomial has real coefficients).
fn polish(
    polynomial: &IntegerPolynomial,
    real: Integer,
    imaginary: Integer,
    bits: u64,
    run: &Run,
) -> Result<GaussianInteger, PolynomialError> {
    let mut point = super::newton::Point {
        real,
        imaginary,
        precision: bits,
    };
    for _ in 0..POLISH_STEPS {
        let Some((re, im)) = super::newton::step(polynomial, &point, run)? else {
            break;
        };
        point.real = point.real.subtract(&re);
        point.imaginary = point.imaginary.subtract(&im);
        if re.bit_length() <= 1 && im.bit_length() <= 1 {
            break;
        }
    }
    Ok((point.real, point.imaginary))
}

fn multiply(
    a: &GaussianInteger,
    b: &GaussianInteger,
    run: &Run,
) -> Result<GaussianInteger, PolynomialError> {
    Ok((
        a.0.multiply(&b.0, run)?.subtract(&a.1.multiply(&b.1, run)?),
        a.0.multiply(&b.1, run)?.add(&a.1.multiply(&b.0, run)?),
    ))
}

fn norm(a: &GaussianInteger, run: &Run) -> Result<Integer, PolynomialError> {
    Ok(a.0.multiply(&a.0, run)?.add(&a.1.multiply(&a.1, run)?))
}

/// `2^(bits n) p(X / 2^bits)` for the scaled point `X`.
fn evaluate(
    coefficients: &[Integer],
    point: &GaussianInteger,
    bits: u64,
    run: &Run,
) -> Result<GaussianInteger, PolynomialError> {
    let n = coefficients.len() - 1;
    let mut value = (Integer::ZERO, Integer::ZERO);
    for (k, c) in coefficients.iter().enumerate().rev() {
        run.check()?;
        value = multiply(&value, point, run)?;
        value.0 = value.0.add(&c.shift_left(bits * (n - k) as u64));
    }
    Ok(value)
}

/// The integer nearest to `value · 2^bits`, exactly from the double.
fn scaled(value: f64, bits: u64) -> Option<Integer> {
    if !value.is_finite() {
        return None;
    }
    if value == 0.0 {
        return Some(Integer::ZERO);
    }
    let raw = value.to_bits();
    let exponent = ((raw >> 52) & 0x7ff) as i64;
    let fraction = raw & ((1 << 52) - 1);
    let (mantissa, exponent) = if exponent == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1 << 52), exponent - 1075)
    };
    let shift = exponent + bits as i64;
    let magnitude = if shift >= 0 {
        Integer::from_i64(mantissa as i64).shift_left(shift as u64)
    } else if shift > -64 {
        let s = -shift as u32;
        Integer::from_i64(((mantissa >> s) + ((mantissa >> (s - 1)) & 1)) as i64)
    } else {
        Integer::ZERO
    };
    Some(if value < 0.0 {
        magnitude.negate()
    } else {
        magnitude
    })
}

/// `(re + i im) · 2^exponent`, with `max(|re|, |im|)` in `[1, 2)` or zero.
#[derive(Clone, Copy)]
struct Wide {
    re: f64,
    im: f64,
    exponent: i64,
}

impl Wide {
    const ZERO: Wide = Wide {
        re: 0.0,
        im: 0.0,
        exponent: 0,
    };

    fn new(re: f64, im: f64, exponent: i64) -> Wide {
        let m = re.abs().max(im.abs());
        if m == 0.0 || !m.is_finite() {
            return Wide { re, im, exponent };
        }
        let e = ((m.to_bits() >> 52) & 0x7ff) as i64 - 1023;
        let factor = power_of_two(-e);
        Wide {
            re: re * factor,
            im: im * factor,
            exponent: exponent + e,
        }
    }

    fn from_integer(value: &Integer) -> Wide {
        let bits = value.bit_length() as i64;
        if bits <= 62 {
            return Wide::new(value.to_i64().unwrap_or(0) as f64, 0.0, 0);
        }
        let shift = bits - 62;
        let top = value.shift_right_toward_zero(shift as u64);
        Wide::new(top.to_i64().unwrap_or(0) as f64, 0.0, shift)
    }

    fn is_zero(self) -> bool {
        self.re == 0.0 && self.im == 0.0
    }

    fn times(self, z: (f64, f64)) -> Wide {
        Wide::new(
            self.re * z.0 - self.im * z.1,
            self.re * z.1 + self.im * z.0,
            self.exponent,
        )
    }

    fn plus(self, other: Wide) -> Wide {
        if self.is_zero() {
            return other;
        }
        if other.is_zero() {
            return self;
        }
        let (big, small) = if self.exponent >= other.exponent {
            (self, other)
        } else {
            (other, self)
        };
        let gap = big.exponent - small.exponent;
        if gap > 120 {
            return big;
        }
        let factor = power_of_two(-gap);
        Wide::new(
            big.re + small.re * factor,
            big.im + small.im * factor,
            big.exponent,
        )
    }

    /// `self / other` as an ordinary complex double (`None` on overflow).
    fn over(self, other: Wide) -> Option<(f64, f64)> {
        let d = other.re * other.re + other.im * other.im;
        if d == 0.0 {
            return None;
        }
        let re = (self.re * other.re + self.im * other.im) / d;
        let im = (self.im * other.re - self.re * other.im) / d;
        let gap = self.exponent - other.exponent;
        if gap > 1000 {
            return None;
        }
        let factor = if gap < -1000 { 0.0 } else { power_of_two(gap) };
        Some((re * factor, im * factor))
    }
}

fn power_of_two(e: i64) -> f64 {
    if e < -1000 {
        return 0.0;
    }
    f64::from_bits(((e.clamp(-1022, 1023) + 1023) as u64) << 52)
}

/// Approximations of all roots by the Aberth–Ehrlich iteration.
fn approximate(
    coefficients: &[Integer],
    run: &Run,
) -> Result<Option<Vec<(f64, f64)>>, PolynomialError> {
    let n = coefficients.len() - 1;
    let wide: Vec<Wide> = coefficients.iter().map(Wide::from_integer).collect();
    // Fujiwara's bound, in powers of two, on the root moduli.
    let log2 = |w: &Wide| w.exponent as f64 + w.re.abs().max(w.im.abs()).log2();
    let top = log2(&wide[n]);
    let mut radius = f64::NEG_INFINITY;
    for (k, w) in wide.iter().enumerate().take(n) {
        if !w.is_zero() {
            radius = radius.max((log2(w) - top) / (n - k) as f64);
        }
    }
    if !radius.is_finite() || radius.abs() > 900.0 {
        return Ok(None);
    }
    let r = 2f64.powf(radius);
    let mut z: Vec<(f64, f64)> = (0..n)
        .map(|k| {
            let angle = std::f64::consts::TAU * k as f64 / n as f64 + 0.4;
            (r * angle.cos(), r * angle.sin())
        })
        .collect();
    let mut settled = 0;
    for _ in 0..ITERATIONS {
        run.check()?;
        let mut largest: f64 = 0.0;
        for i in 0..n {
            let zi = z[i];
            let mut value = wide[n];
            let mut slope = Wide::ZERO;
            for c in wide[..n].iter().rev() {
                slope = slope.times(zi).plus(value);
                value = value.times(zi).plus(*c);
            }
            if value.is_zero() {
                continue;
            }
            let Some(w) = value.over(slope) else {
                return Ok(None);
            };
            let Some(step) = aberth_step(&z, i, zi, w) else {
                return Ok(None);
            };
            z[i] = (zi.0 - step.0, zi.1 - step.1);
            let size = z[i].0.hypot(z[i].1).max(f64::MIN_POSITIVE);
            largest = largest.max(step.0.hypot(step.1) / size);
        }
        if largest < 1e-15 {
            settled += 1;
            if settled == 2 {
                return Ok(Some(z));
            }
        }
    }
    Ok(Some(z))
}
