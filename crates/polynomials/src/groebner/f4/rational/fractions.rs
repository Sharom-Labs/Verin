//! Rational functions in one variable modulo a prime from their values.

use verin_number_theory::Modulus;

use super::super::pace::{Pace, Stop};

/// How many values more than necessary a function has to fit, so that an
/// accident is unlikely. The proof would notice it.
pub(super) const SPARE_VALUES: usize = 3;

/// A quotient of coprime polynomials, the constants first. The constant of
/// the denominator is 1.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Fraction {
    pub(super) numerator: Vec<u32>,
    pub(super) denominator: Vec<u32>,
}

/// Interpolation at the points `1, 2, ..., count` modulo a prime between
/// `2^31` and `2^32`.
pub(super) struct Interpolation {
    modulus: Modulus,
    /// The product of `z - j` over all points `j`.
    product: Vec<u64>,
    /// For each point the polynomial that is 1 there and 0 at the others.
    parts: Vec<Vec<u32>>,
}

impl Interpolation {
    pub(super) fn new(
        modulus: Modulus,
        count: usize,
        pace: &Pace<'_>,
    ) -> Result<Interpolation, Stop> {
        let p = modulus.value();
        pace.charge(6 * (count as u64).pow(2))?;
        let mut product = vec![1u64];
        for point in 1..=count as u64 {
            // Times `z - point`.
            product.push(0);
            for index in (0..product.len()).rev() {
                let above = index.checked_sub(1).map_or(0, |below| product[below]);
                product[index] = (above + (p - point) * product[index]) % p;
            }
        }
        let mut parts = Vec::with_capacity(count);
        for point in 1..=count as u64 {
            // The quotient by `z - point`, and its value at the point.
            let mut quotient = vec![0u64; count];
            let mut carry = 0;
            for index in (0..count).rev() {
                carry = (product[index + 1] + point * carry) % p;
                quotient[index] = carry;
            }
            let value = quotient
                .iter()
                .rev()
                .fold(0, |value, &coefficient| (value * point + coefficient) % p);
            let scale = modulus.inverse(value).expect("the points are distinct");
            parts.push(quotient.iter().map(|c| (c * scale % p) as u32).collect());
        }
        Ok(Interpolation {
            modulus,
            product,
            parts,
        })
    }

    /// The fraction with the least sum of degrees that has these values at
    /// the points, if that fits [`SPARE_VALUES`] values more than it has
    /// coefficients to choose. `None` also if its denominator is 0 at 0.
    ///
    /// The rows `(r, t)` of the Euclidean algorithm for the product of all
    /// `z - j` and the interpolating polynomial have `r = t f` at the points.
    /// A fraction with few coefficients is among them, next to a quotient of
    /// high degree (Monagan, "Maximal quotient rational reconstruction",
    /// ISSAC 2004).
    pub(super) fn fraction(
        &self,
        values: impl Iterator<Item = u32>,
        pace: &Pace<'_>,
    ) -> Result<Option<Fraction>, Stop> {
        let p = self.modulus.value();
        let count = self.parts.len();
        pace.charge(8 * (count as u64).pow(2))?;
        let mut polynomial = vec![0u64; count];
        for (value, part) in values.zip(&self.parts) {
            for (slot, &coefficient) in polynomial.iter_mut().zip(part) {
                // Below 2^32 + (2^32 - 1)^2 < 2^64.
                *slot = (*slot + u64::from(value) * u64::from(coefficient)) % p;
            }
        }
        trim(&mut polynomial);
        let (mut last, mut remainder) = (self.product.clone(), polynomial);
        let (mut before, mut factor) = (Vec::new(), vec![1u64]);
        let mut best: Option<(usize, Vec<u64>, Vec<u64>)> = None;
        while !remainder.is_empty() {
            let size = remainder.len() + factor.len();
            if best.as_ref().is_none_or(|(least, ..)| size < *least) {
                best = Some((size, remainder.clone(), factor.clone()));
            }
            let quotient = self.divide(&mut last, &remainder);
            subtract_product(&mut before, &quotient, &factor, p);
            std::mem::swap(&mut last, &mut remainder);
            std::mem::swap(&mut before, &mut factor);
        }
        let Some((size, numerator, denominator)) = best else {
            return Ok(None);
        };
        // One of the `size` coefficients can be chosen freely.
        if size - 1 + SPARE_VALUES > count {
            return Ok(None);
        }
        let Some(scale) = self.modulus.inverse(denominator[0]) else {
            return Ok(None);
        };
        let scaled = |values: &[u64]| values.iter().map(|c| (c * scale % p) as u32).collect();
        Ok(Some(Fraction {
            numerator: scaled(&numerator),
            denominator: scaled(&denominator),
        }))
    }

    /// The quotient; the dividend becomes the remainder.
    fn divide(&self, dividend: &mut Vec<u64>, divisor: &[u64]) -> Vec<u64> {
        let p = self.modulus.value();
        let degree = divisor.len() - 1;
        let Some(length) = dividend.len().checked_sub(degree) else {
            return Vec::new();
        };
        let inverse = self.modulus.inverse(divisor[degree]);
        let inverse = inverse.expect("a leading coefficient modulo a prime");
        let mut quotient = vec![0; length];
        for index in (0..length).rev() {
            let factor = dividend[index + degree] * inverse % p;
            quotient[index] = factor;
            if factor != 0 {
                let negative = p - factor;
                for (slot, &coefficient) in dividend[index..].iter_mut().zip(divisor) {
                    *slot = (*slot + negative * coefficient) % p;
                }
            }
        }
        trim(dividend);
        quotient
    }
}

fn trim(polynomial: &mut Vec<u64>) {
    while polynomial.last() == Some(&0) {
        polynomial.pop();
    }
}

/// `target -= left * right`.
fn subtract_product(target: &mut Vec<u64>, left: &[u64], right: &[u64], p: u64) {
    if left.is_empty() || right.is_empty() {
        return;
    }
    let length = left.len() + right.len() - 1;
    if target.len() < length {
        target.resize(length, 0);
    }
    for (shift, &a) in left.iter().enumerate() {
        let negative = (p - a) % p;
        for (slot, &b) in target[shift..].iter_mut().zip(right) {
            *slot = (*slot + negative * b) % p;
        }
    }
    trim(target);
}
