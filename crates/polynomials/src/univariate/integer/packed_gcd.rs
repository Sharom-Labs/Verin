//! Single-prime reconstruction for dense, small-coefficient polynomials.
//! If the symmetric residues do not reconstruct a common divisor, fall
//! back to the existing multi-prime algorithm.

use std::ops::{Add, Mul, Neg};

use verin_arithmetic::Integer;
use verin_execution::Run;
use verin_number_theory::{Modulus, remainder_u64};

use super::IntegerPolynomial;
use crate::univariate::GCD_TRANSFORM_PRIME;
use crate::{ModularPolynomial, PolynomialError};

pub(super) type Gcd = (IntegerPolynomial, IntegerPolynomial, IntegerPolynomial);

const TRANSFORM_CROSSOVER: usize = 27 * 1024;
// The narrow rows stay competitive past the original packed crossover.
const NARROW_CROSSOVER: usize = 33 * 1024;
// Bound the extra transform attempt on inputs outside the packing limit.
const WIDE_TRANSFORM_LIMIT: usize = 1 << 17;

pub(super) fn try_gcd(
    a: &IntegerPolynomial,
    b: &IntegerPolynomial,
    run: &Run,
) -> Result<Option<Gcd>, PolynomialError> {
    let short = a.coefficients().len().min(b.coefficients().len());
    let long = a.coefficients().len().max(b.coefficients().len());
    if short < 80 || long / 2 > short {
        return Ok(None);
    }
    let height = a
        .coefficients()
        .iter()
        .chain(b.coefficients())
        .map(Integer::bit_length)
        .max()
        .unwrap_or(0);
    let bits = height as usize + 2;
    if bits > 28 {
        return Ok(None);
    }
    run.check()?;
    let leading_a = a.leading_coefficient();
    let leading_b = b.leading_coefficient();
    let packed_limit = if long <= 50_000 { 1_000_000 } else { 260_000 };
    let fits_packed = long.saturating_mul(bits) <= packed_limit;
    // A balanced image modulo 127 fits a whole fused row in i16. Try
    // it only on large, low-height inputs, where the cheaper rows can
    // pay for a failed lift. A nonconstant lift must pass exact division.
    if fits_packed
        && long <= NARROW_CROSSOVER
        && short >= 2_048
        && height <= 16
        && let Some(gcd) = try_packed_image::<i16>(a, b, bits, height as usize, run)?
    {
        return Ok(Some(gcd));
    }
    // Above the crossover, try the native transform field. Its image and
    // cofactor checks do not require the large packed division to fit.
    if long > TRANSFORM_CROSSOVER
        && (fits_packed || (long <= WIDE_TRANSFORM_LIMIT && height <= 16))
        && remainder_u64(&leading_a, GCD_TRANSFORM_PRIME) != 0
        && remainder_u64(&leading_b, GCD_TRANSFORM_PRIME) != 0
    {
        let modulus = Modulus::new(GCD_TRANSFORM_PRIME).expect("nonzero prime");
        let aa = ModularPolynomial::from_integer_polynomial(a, modulus);
        let bb = ModularPolynomial::from_integer_polynomial(b, modulus);
        let (image, relation) = aa.gcd_with_relation(&bb, run)?;
        if image.degree() == Some(0) {
            return Ok(Some((
                IntegerPolynomial::constant(Integer::ONE),
                a.clone(),
                b.clone(),
            )));
        }
        let gamma = leading_a.gcd(&leading_b, run)?;
        let g = image
            .scale(remainder_u64(&gamma, GCD_TRANSFORM_PRIME))
            .to_symmetric_integer_polynomial();
        if let Some(relation) = relation
            && let Some(result) = relate(a, b, &g, relation, height as usize, run)?
        {
            return Ok(Some(result));
        }
        if fits_packed {
            if let Some(result) = packed_quotients(a, b, g, bits, height as usize, run)? {
                return Ok(Some(result));
            }
        } else {
            // If a half-GCD block did not give the cofactors, divide in
            // this same field before resorting to another prime image.
            let left = aa.divide_exact_fast(&image, run)?;
            let right = bb.divide_exact_fast(&image, run)?;
            if let Some(result) = lift_cofactors(a, b, g, left, right, run)? {
                return Ok(Some(result));
            }
        }
    }
    if !fits_packed {
        let prime = i32::PRIME;
        if remainder_u64(&leading_a, prime) == 0 || remainder_u64(&leading_b, prime) == 0 {
            return Ok(None);
        }
        let modulus = Modulus::new(prime).expect("nonzero prime");
        return reconstruct_with_cofactors(a, b, modulus, run);
    }
    try_packed_image::<i32>(a, b, bits, height as usize, run)
}

fn try_packed_image<L: Residue>(
    a: &IntegerPolynomial,
    b: &IntegerPolynomial,
    bits: usize,
    height: usize,
    run: &Run,
) -> Result<Option<Gcd>, PolynomialError> {
    let prime = L::PRIME;
    let leading_a = a.leading_coefficient();
    let leading_b = b.leading_coefficient();
    if remainder_u64(&leading_a, prime) == 0 || remainder_u64(&leading_b, prime) == 0 {
        return Ok(None);
    }
    let modulus = Modulus::new(prime).expect("nonzero prime");
    let make_image = |p: &IntegerPolynomial| {
        p.coefficients()
            .iter()
            .map(|c| L::from_canonical(remainder_u64(c, prime)))
            .collect::<Vec<_>>()
    };
    let image = gcd_image(make_image(a), make_image(b), modulus, run)?;
    if image.len() <= 1 {
        return Ok(Some((
            IntegerPolynomial::constant(Integer::ONE),
            a.clone(),
            b.clone(),
        )));
    }
    let leading = image.last().expect("nonconstant image").canonical();
    let gamma = leading_a.gcd(&leading_b, run)?;
    let inv = modulus.inverse(leading).expect("nonzero residue");
    let scale = |lead| L::from_canonical(modulus.multiply(lead, inv));
    let scale = if prime == i16::PRIME {
        // The primitive divisor's leading coefficient divides gamma, but
        // scaling by gamma can wrap small coefficients if its cofactors
        // share a large leading factor. Prefer the smallest maximum absolute
        // coefficient among the possible positive leads. This only orders the
        // search: the packed quotient check still proves divisibility.
        let gamma = gamma
            .to_i64()
            .expect("narrow inputs have short coefficients") as u64;
        let Some(s) = (1..=gamma.min(prime / 2))
            .filter(|&lead| gamma.is_multiple_of(lead))
            .map(scale)
            .min_by_key(|&s| {
                image
                    .iter()
                    .map(|&c| {
                        let r: i64 = (c * s).fold().into();
                        r.unsigned_abs()
                    })
                    .max()
                    .unwrap_or(0)
            })
        else {
            return Ok(None);
        };
        s
    } else {
        scale(remainder_u64(&gamma, prime))
    };
    let g = IntegerPolynomial::new(
        image
            .into_iter()
            .map(|c| Integer::from_i64((c * scale).fold().into()))
            .collect(),
    );
    packed_quotients(a, b, g, bits, height, run)
}

fn packed_quotients(
    a: &IntegerPolynomial,
    b: &IntegerPolynomial,
    g: IntegerPolynomial,
    bits: usize,
    height: usize,
    run: &Run,
) -> Result<Option<Gcd>, PolynomialError> {
    let g = g.primitive_part(run)?;
    let g = if g.leading_coefficient().is_negative() {
        g.negate()
    } else {
        g
    };
    let g_bits = coefficient_bits(&g);
    let long = a.coefficients().len().max(b.coefficients().len());
    let quotient_terms = long + 1 - g.coefficients().len();
    let count = g.coefficients().len().min(quotient_terms);
    let term_bits = usize::BITS as usize - count.leading_zeros() as usize;
    let bits = bits.max(2 * g_bits + term_bits + 1);
    let av = evaluate(a, bits);
    let bv = evaluate(b, bits);
    // The chosen prime preserves both leading terms, so the degree of its
    // gcd is an upper bound on the degree of the integer gcd. A candidate
    // of that degree that divides both must be the gcd by Gauss's lemma.
    let g_at_base = evaluate(&g, bits);
    let quotient = |input: &IntegerPolynomial, value: &Integer| -> Result<_, PolynomialError> {
        // The packed divisor is positive. Dividing its magnitude keeps
        // the wide divide-and-conquer path available for either sign.
        let (q, rem) = if value.is_negative() {
            let (q, rem) = value.negate().divide_floor_wide(&g_at_base, run)?;
            (q.negate(), rem)
        } else {
            value.divide_floor_wide(&g_at_base, run)?
        };
        if !rem.is_zero() {
            return Ok(None);
        }
        let q = interpolate(&q, bits);
        // Check with a second evaluation wide enough that every coefficient
        // of g*q-input has magnitude less than the base. In that range a
        // vanishing evaluation forces all coefficients to vanish, starting
        // with the constant term modulo the base.
        let count = g.coefficients().len().min(q.coefficients().len());
        let terms_bits = usize::BITS as usize - count.leading_zeros() as usize;
        let width = (g_bits + coefficient_bits(&q) + terms_bits).max(height) + 1;
        if width <= bits {
            return Ok(Some(q));
        }
        if width >= 64 {
            return Ok(None);
        }
        if evaluate(&g, width).multiply_wide(&evaluate(&q, width), run)? == evaluate(input, width) {
            Ok(Some(q))
        } else {
            Ok(None)
        }
    };
    let Some(left) = quotient(a, &av)? else {
        return Ok(None);
    };
    let Some(right) = quotient(b, &bv)? else {
        return Ok(None);
    };
    Ok(Some((g, left, right)))
}

/// Recover small cofactors from the same prime image rather than
/// performing long exact divisions of the dense integer inputs. A
/// coincidental reconstruction or unlucky prime fails the product
/// checks and falls back to CRT. The degree of the image bounds the
/// true gcd degree because the prime preserves both input degrees.
fn reconstruct_with_cofactors(
    a: &IntegerPolynomial,
    b: &IntegerPolynomial,
    modulus: Modulus,
    run: &Run,
) -> Result<Option<Gcd>, PolynomialError> {
    let aa = ModularPolynomial::from_integer_polynomial(a, modulus);
    let bb = ModularPolynomial::from_integer_polynomial(b, modulus);
    let (g, left, right) = aa.gcd(&bb, run)?;
    if g.degree() == Some(0) {
        return Ok(Some((
            IntegerPolynomial::constant(Integer::ONE),
            a.clone(),
            b.clone(),
        )));
    }
    let gamma = a.leading_coefficient().gcd(&b.leading_coefficient(), run)?;
    let candidate = g
        .scale(remainder_u64(&gamma, modulus.value()))
        .to_symmetric_integer_polynomial();
    lift_cofactors(a, b, candidate, left, right, run)
}

fn lift_cofactors(
    a: &IntegerPolynomial,
    b: &IntegerPolynomial,
    candidate: IntegerPolynomial,
    left: ModularPolynomial,
    right: ModularPolynomial,
    run: &Run,
) -> Result<Option<Gcd>, PolynomialError> {
    let modulus = left.modulus();
    let candidate = candidate.primitive_part(run)?;
    let candidate = if candidate.leading_coefficient().is_negative() {
        candidate.negate()
    } else {
        candidate
    };
    let inverse = modulus
        .inverse(remainder_u64(
            &candidate.leading_coefficient(),
            modulus.value(),
        ))
        .ok_or(PolynomialError::NotInvertible)?;
    let left = left.scale(inverse).to_symmetric_integer_polynomial();
    let right = right.scale(inverse).to_symmetric_integer_polynomial();
    if candidate.multiply(&left, run)? != *a || candidate.multiply(&right, run)? != *b {
        return Ok(None);
    }
    Ok(Some((candidate, left, right)))
}

fn coefficient_bits(p: &IntegerPolynomial) -> usize {
    p.coefficients()
        .iter()
        .map(Integer::bit_length)
        .max()
        .unwrap_or(0) as usize
}

/// Insert short coefficients into compact slots, splitting words only at
/// slot boundaries that cross a limb. Subtract signs once at the end.
fn evaluate(p: &IntegerPolynomial, bits: usize) -> Integer {
    let words = (bits * p.coefficients().len()).div_ceil(64);
    let mut pos = vec![0; words];
    let mut neg = vec![0; words];
    for (i, c) in p.coefficients().iter().enumerate() {
        let c = c.to_i64().expect("coefficients fit in a slot");
        let out = if c < 0 { &mut neg } else { &mut pos };
        let value = c.unsigned_abs();
        let offset = i * bits;
        let shift = offset % 64;
        out[offset / 64] |= value << shift;
        if shift + bits > 64 {
            out[offset / 64 + 1] |= value >> (64 - shift);
        }
    }
    Integer::from_sign_and_limbs(false, pos).subtract(&Integer::from_sign_and_limbs(false, neg))
}

fn interpolate(value: &Integer, bits: usize) -> IntegerPolynomial {
    let magnitude = value.magnitude_limbs();
    let count = (value.bit_length() as usize).div_ceil(bits) + 1;
    let base = 1_u64 << bits;
    let mut carry = 0;
    let mut coeffs = Vec::with_capacity(count);
    for i in 0..count {
        let offset = i * bits;
        let shift = offset % 64;
        let word = |i| magnitude.get(i).copied().unwrap_or(0);
        let mut digit = word(offset / 64) >> shift;
        if shift + bits > 64 {
            digit |= word(offset / 64 + 1) << (64 - shift);
        }
        digit = (digit & (base - 1)) + carry;
        carry = u64::from(digit >= base / 2);
        let coefficient = digit as i64 - (carry * base) as i64;
        coeffs.push(Integer::from_i64(if value.is_negative() {
            -coefficient
        } else {
            coefficient
        }));
    }
    IntegerPolynomial::new(coeffs)
}

trait Residue:
    Copy + PartialEq + Add<Output = Self> + Mul<Output = Self> + Neg<Output = Self> + Into<i64>
{
    const PRIME: u64;
    const ZERO: Self;
    fn fold(self) -> Self;
    fn from_canonical(value: u64) -> Self;
    fn canonical(self) -> u64;
}

// For p = 2^k - 1 and B = floor(p/2), a fused row adds at most two
// products in [-B, B] to a residue. The signed upper bits are then
// in [-B, B-1]. One fold and one conditional subtraction suffice.
macro_rules! balanced_residue {
    ($lane:ty, $k:literal) => {
        impl Residue for $lane {
            const PRIME: u64 = (1 << $k) - 1;
            const ZERO: Self = 0;

            #[inline]
            fn fold(self) -> Self {
                let prime = Self::PRIME as Self;
                let value = (self & prime) + (self >> $k);
                value - Self::from(value > prime / 2) * prime
            }

            #[inline]
            fn from_canonical(value: u64) -> Self {
                (value as Self).fold()
            }

            #[inline]
            fn canonical(self) -> u64 {
                (self + Self::from(self < 0) * Self::PRIME as Self) as u64
            }
        }
    };
}

balanced_residue!(i16, 7);
balanced_residue!(i32, 13);

fn gcd_image<L: Residue>(
    mut a: Vec<L>,
    mut b: Vec<L>,
    p: Modulus,
    run: &Run,
) -> Result<Vec<L>, PolynomialError> {
    if a.len() < b.len() {
        std::mem::swap(&mut a, &mut b);
    }
    while b.len() > 1 {
        run.check()?;
        let deg = b.len() - 1;
        let inverse = L::from_canonical(p.inverse(b[deg].canonical()).expect("nonzero residue"));
        let mut rows = 0;
        while a.len() > deg + 1 {
            if rows == 64 {
                run.check()?;
                rows = 0;
            }
            rows += 1;
            let top = a.pop().expect("nonempty dividend");
            let high = (-top * inverse).fold();
            let next = a.pop().expect("second leading coefficient");
            let low = (-(next + high * b[deg - 1]).fold() * inverse).fold();
            let start = a.len() - deg;
            subtract_two_rows(&mut a[start..], &b[..deg], low, high);
        }
        if a.len() > deg {
            let top = a.pop().expect("nonempty dividend");
            let factor = (-top * inverse).fold();
            let start = a.len() - deg;
            subtract_row(&mut a[start..], &b[..deg], factor);
        }
        while a.last() == Some(&L::ZERO) {
            a.pop();
        }
        std::mem::swap(&mut a, &mut b);
    }
    Ok(if b.is_empty() { a } else { b })
}

// Keep the independent row updates in their own unit so the compiler
// vectorizes across consecutive coefficients, not across quotient steps.
#[inline(never)]
fn subtract_row<L: Residue>(a: &mut [L], b: &[L], factor: L) {
    for (r, &d) in a.iter_mut().zip(b) {
        *r = (*r + factor * d).fold();
    }
}

/// Eliminate two leading terms using a linear quotient. The leading
/// coefficients determine both quotient terms before touching the rest
/// of the dividend, so the expensive rows need only one pass.
#[inline(never)]
fn subtract_two_rows<L: Residue>(a: &mut [L], b: &[L], low: L, high: L) {
    let Some((first, a)) = a.split_first_mut() else {
        return;
    };
    *first = (*first + low * b[0]).fold();
    for ((r, &u), &v) in a.iter_mut().zip(&b[1..]).zip(b) {
        *r = (*r + low * u + high * v).fold();
    }
}
/// Reconstruct and certify both cofactors directly from a modular
/// syzygy: u*a + v*b = 0. Scaling v to the leading coefficient of a/g
/// gives the left cofactor, and scaling -u gives the right cofactor.
fn relate(
    a: &IntegerPolynomial,
    b: &IntegerPolynomial,
    g: &IntegerPolynomial,
    relation: [ModularPolynomial; 2],
    height: usize,
    run: &Run,
) -> Result<Option<Gcd>, PolynomialError> {
    let g = g.primitive_part(run)?;
    let g = if g.leading_coefficient().is_negative() {
        g.negate()
    } else {
        g
    };
    let [right, left] = relation;
    let m = left.modulus();
    let Some(inverse) = m.inverse(m.multiply(
        remainder_u64(&g.leading_coefficient(), m.value()),
        left.leading_coefficient(),
    )) else {
        return Ok(None);
    };
    let scale = m.multiply(inverse, remainder_u64(&a.leading_coefficient(), m.value()));
    let left = left.scale(scale).to_symmetric_integer_polynomial();
    let right = right
        .scale(m.value() - scale)
        .to_symmetric_integer_polynomial();
    let terms = g
        .coefficients()
        .len()
        .min(left.coefficients().len().max(right.coefficients().len()));
    let terms_bits = usize::BITS as usize - terms.leading_zeros() as usize;
    let width =
        (coefficient_bits(&g) + coefficient_bits(&left).max(coefficient_bits(&right)) + terms_bits)
            .max(height)
            + 1;
    if width >= 64 {
        return Ok(None);
    }
    // The degree-preserving prime bounds the gcd degree. This width
    // bounds each coefficient of the product minus the input strictly
    // below the evaluation base, so these are exact divisibility checks.
    let g_at = evaluate(&g, width);
    if g_at.multiply_wide(&evaluate(&left, width), run)? != evaluate(a, width)
        || g_at.multiply_wide(&evaluate(&right, width), run)? != evaluate(b, width)
    {
        return Ok(None);
    }
    Ok(Some((g, left, right)))
}
