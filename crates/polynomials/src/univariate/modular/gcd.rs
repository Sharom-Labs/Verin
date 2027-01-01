//! Greatest common divisors by Euclid's algorithm.

use verin_execution::Run;

use super::{ModularPolynomial, fast, word};
use crate::PolynomialError;
use crate::univariate::transform;

// Inverse 0 is the sentinel for nonunits, including for composite moduli.
const fn small_inverses() -> [[u8; 64]; 64] {
    let mut table = [[0; 64]; 64];
    let mut modulus = 2;
    while modulus < 64 {
        let mut a = 1;
        while a < modulus {
            let mut b = a;
            while b < modulus {
                if (a * b) % modulus == 1 {
                    table[modulus][a] = b as u8;
                    table[modulus][b] = a as u8;
                    break;
                }
                b += 1;
            }
            a += 1;
        }
        modulus += 1;
    }
    table
}

static SMALL_INVERSES: [[u8; 64]; 64] = small_inverses();

// For a small fixed modulus, 32-bit lanes suffice for all delayed
// updates and reduction by a constant can be vectorized. Euclid still
// accepts a composite modulus as long as the pivots are units.
fn gcd_small<const M: u32>(
    left: &ModularPolynomial,
    right: &ModularPolynomial,
    run: &Run,
) -> Result<ModularPolynomial, PolynomialError> {
    let mut a: Vec<_> = left.coefficients().iter().map(|&c| c as u32).collect();
    let mut b: Vec<_> = right.coefficients().iter().map(|&c| c as u32).collect();
    if a.len() < b.len() {
        std::mem::swap(&mut a, &mut b);
    }
    let inverses = &SMALL_INVERSES[M as usize];
    while let Some(&leading) = b.last() {
        run.check()?;
        let inverse = u32::from(inverses[leading as usize]);
        if inverse == 0 {
            return Err(PolynomialError::NotInvertible);
        }
        if b.len() == 1 {
            return Ok(ModularPolynomial::constant(left.modulus(), 1));
        }
        let row = &b[..b.len() - 1];
        // At most 4096 products smaller than M² contribute to one slot.
        while a.len() >= b.len() {
            run.check()?;
            let top = a.pop().expect("nonempty dividend") % M;
            let factor = M - top * inverse % M;
            if factor != M {
                let offset = a.len() - row.len();
                for (slot, &c) in a[offset..].iter_mut().zip(row) {
                    *slot += factor * c;
                }
            }
        }
        for slot in &mut a {
            *slot %= M;
        }
        a.truncate(a.iter().rposition(|&c| c != 0).map_or(0, |i| i + 1));
        std::mem::swap(&mut a, &mut b);
    }
    let Some(&leading) = a.last() else {
        return Ok(ModularPolynomial::zero(left.modulus()));
    };
    let inverse = u32::from(inverses[leading as usize]);
    if inverse == 0 {
        return Err(PolynomialError::NotInvertible);
    }
    Ok(ModularPolynomial::from_normalized(
        left.modulus(),
        a.into_iter().map(|c| u64::from(c * inverse % M)).collect(),
    ))
}

impl ModularPolynomial {
    /// `(g, self / g, other / g)` with `g` the monic greatest common
    /// divisor, so a checker multiplies back. When both are zero, `g` and
    /// both cofactors are zero (`0 = 0 * 0` still multiplies back).
    /// Needs invertible leading coefficients along the way, which a prime
    /// modulus guarantees ([`PolynomialError::NotInvertible`] otherwise).
    pub fn gcd(
        &self,
        other: &ModularPolynomial,
        run: &Run,
    ) -> Result<(ModularPolynomial, ModularPolynomial, ModularPolynomial), PolynomialError> {
        self.check_modulus(other)?;
        let gcd = self.gcd_only(other, run)?;
        if gcd.is_zero() {
            return Ok((gcd.clone(), gcd.clone(), gcd));
        }
        let left = self.divide_exact_fast(&gcd, run)?;
        let right = other.divide_exact_fast(&gcd, run)?;
        Ok((gcd, left, right))
    }

    /// The product; long factors go through number-theoretic transforms.
    /// [`Self::multiply`] is always the schoolbook product, which the
    /// extracted checkers rely on.
    #[doc(hidden)]
    pub fn multiply_fast(
        &self,
        other: &ModularPolynomial,
        run: &Run,
    ) -> Result<ModularPolynomial, PolynomialError> {
        self.check_modulus(other)?;
        let shorter = self.coefficients.len().min(other.coefficients.len());
        let longer = self.coefficients.len().max(other.coefficients.len());
        if transform::prefers_residues(shorter, longer, self.modulus.value()) {
            return fast::product(self, other, run);
        }
        self.multiply(other, run)
    }

    pub(crate) fn divide_exact_fast(
        &self,
        divisor: &Self,
        run: &Run,
    ) -> Result<Self, PolynomialError> {
        self.check_modulus(divisor)?;
        let (quotient, remainder) = fast::divide(self, divisor, run)?;
        if remainder.is_zero() {
            Ok(quotient)
        } else {
            Err(PolynomialError::NotDivisible)
        }
    }

    /// Division with remainder, by Newton's iteration when the divisor and
    /// the quotient are long.
    pub(crate) fn divide_with_remainder_fast(
        &self,
        divisor: &Self,
        run: &Run,
    ) -> Result<(Self, Self), PolynomialError> {
        self.check_modulus(divisor)?;
        fast::divide(self, divisor, run)
    }

    /// Fast GCD and an optional relation from a degree-preserving prime image.
    pub(crate) fn gcd_with_relation(
        &self,
        other: &Self,
        run: &Run,
    ) -> Result<(Self, Option<[Self; 2]>), PolynomialError> {
        debug_assert_eq!(
            self.modulus().value(),
            crate::univariate::GCD_TRANSFORM_PRIME
        );
        self.check_modulus(other)?;
        fast::gcd_with_relation(self, other, run)
    }

    /// The monic gcd without cofactors.
    pub(crate) fn gcd_only(
        &self,
        other: &ModularPolynomial,
        run: &Run,
    ) -> Result<ModularPolynomial, PolynomialError> {
        self.check_modulus(other)?;
        let length = self.coefficients().len().max(other.coefficients().len());
        let modulus = self.modulus.value();
        // In this range the table of inverses and delayed word updates are
        // cheaper at small moduli than constructing half-GCD matrices.
        if length <= 4096 && modulus < SMALL_INVERSES.len() as u64 {
            macro_rules! dispatch {
                ($($prime:literal),+) => {
                    match modulus {
                        $($prime => gcd_small::<$prime>(self, other, run),)+
                        _ => self.gcd_delayed(other, run),
                    }
                };
            }
            return dispatch!(
                2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61
            );
        }
        if length > fast::GCD_CUTOFF && modulus > 1 && verin_number_theory::is_prime_u64(modulus) {
            return fast::gcd(self, other, run);
        }
        if modulus <= (1 << 26) && length <= 4096 {
            return self.gcd_delayed(other, run);
        }
        if modulus < word::MAXIMUM_MODULUS {
            return word::gcd(self, other, run);
        }
        let mut larger = self.clone();
        let mut smaller = other.clone();
        if larger.degree() < smaller.degree() {
            std::mem::swap(&mut larger, &mut smaller);
        }
        while !smaller.is_zero() {
            run.check()?;
            let (_, remainder) = larger.divide_with_remainder(&smaller, run)?;
            larger = smaller;
            smaller = remainder;
        }
        larger.make_monic()
    }

    // Each slot accumulates at most 4096 products below modulus²,
    // starting with one residue, so nothing reaches 2^64. Pop the leading
    // slot as it is reduced: Euclid doesn't need the quotient.
    fn gcd_delayed(
        &self,
        other: &ModularPolynomial,
        run: &Run,
    ) -> Result<ModularPolynomial, PolynomialError> {
        let modulus = self.modulus;
        let m = modulus.value();
        let mut a = self.coefficients().to_vec();
        let mut b = other.coefficients().to_vec();
        if a.len() < b.len() {
            std::mem::swap(&mut a, &mut b);
        }
        let inverses = SMALL_INVERSES.get(m as usize);
        while let Some(&leading) = b.last() {
            run.check()?;
            let inverse = if let Some(inverses) = inverses {
                u64::from(inverses[leading as usize])
            } else {
                modulus.inverse(leading).unwrap_or(0)
            };
            if inverse == 0 {
                return Err(PolynomialError::NotInvertible);
            }
            if b.len() == 1 {
                return Ok(ModularPolynomial::constant(modulus, 1));
            }
            let row = &b[..b.len() - 1];
            while a.len() >= b.len() {
                run.check()?;
                let top = a.pop().expect("nonempty dividend") % m;
                if top != 0 {
                    let offset = a.len() - row.len();
                    let factor = m - (top * inverse) % m;
                    for (slot, &c) in a[offset..].iter_mut().zip(row) {
                        *slot += factor * c;
                    }
                }
            }
            for slot in &mut a {
                *slot %= m;
            }
            a.truncate(super::normalized_length(&a));
            std::mem::swap(&mut a, &mut b);
        }
        if let Some(&leading) = a.last()
            && leading != 1
            && let Some(inverses) = inverses
        {
            let inverse = u64::from(inverses[leading as usize]);
            if inverse == 0 {
                return Err(PolynomialError::NotInvertible);
            }
            for coefficient in &mut a {
                *coefficient = (*coefficient * inverse) % m;
            }
            return Ok(ModularPolynomial::from_normalized(modulus, a));
        }
        ModularPolynomial::from_normalized(modulus, a).make_monic()
    }

    /// `(g, s, t)` with `g` the monic gcd and `s * self + t * other = g`
    /// (Bézout), with `deg s < deg other` and `deg t < deg self` when both
    /// degrees are positive. Both zero give zeros.
    pub fn extended_gcd(
        &self,
        other: &ModularPolynomial,
        run: &Run,
    ) -> Result<(ModularPolynomial, ModularPolynomial, ModularPolynomial), PolynomialError> {
        self.check_modulus(other)?;
        let modulus = self.modulus;
        let length = self.coefficients().len().max(other.coefficients().len());
        if length > fast::EXTENDED_CUTOFF && verin_number_theory::is_prime_u64(modulus.value()) {
            return fast::extended_gcd(self, other, run);
        }
        let mut old_r = self.clone();
        let mut r = other.clone();
        let mut old_s = ModularPolynomial::constant(modulus, 1);
        let mut s = ModularPolynomial::zero(modulus);
        let mut old_t = ModularPolynomial::zero(modulus);
        let mut t = ModularPolynomial::constant(modulus, 1);
        while !r.is_zero() {
            run.check()?;
            let (quotient, remainder) = old_r.divide_with_remainder(&r, run)?;
            old_r = r;
            r = remainder;
            let next_s = old_s.subtract(&quotient.multiply(&s, run)?)?;
            old_s = s;
            s = next_s;
            let next_t = old_t.subtract(&quotient.multiply(&t, run)?)?;
            old_t = t;
            t = next_t;
        }
        if old_r.is_zero() {
            let zero = ModularPolynomial::zero(modulus);
            return Ok((zero.clone(), zero.clone(), zero));
        }
        let Some(inverse) = modulus.inverse(old_r.leading_coefficient()) else {
            return Err(PolynomialError::NotInvertible);
        };
        Ok((
            old_r.scale(inverse),
            old_s.scale(inverse),
            old_t.scale(inverse),
        ))
    }
}
