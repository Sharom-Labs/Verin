//! Large dense Euclidean reductions. Half-GCD computes a block of
//! Euclidean steps from the leading halves, then applies the resulting
//! unimodular matrix to the full inputs. Products use exact transforms or
//! Kronecker substitution; long quotients use Newton inversion of reversed series.

use verin_execution::Run;
use verin_number_theory::Modulus;

use super::{ModularPolynomial as Poly, word};
use crate::PolynomialError;
use crate::univariate::transform;

mod convolution;

type Result<T> = std::result::Result<T, PolynomialError>;

const HALF_CUTOFF: usize = 96;

/// Lengths from which the methods built on fast products beat the quadratic
/// ones, by instruction counts of the release build.
pub(super) struct Cutoffs {
    /// Of the divisor and of the quotient, for Newton's iteration.
    newton: usize,
    /// Of the longer input, for Bézout cofactors by the half-GCD.
    pub(super) extended: usize,
    /// Of the longer input, for a gcd alone.
    pub(super) gcd: usize,
}

/// The shortest of them all.
pub(super) const SHORTEST_CUTOFF: usize = 48;

/// Products cost more in a field that needs more primes for them.
pub(super) fn cutoffs(modulus: u64) -> Cutoffs {
    let (newton, extended, gcd) = if modulus == crate::univariate::GCD_TRANSFORM_PRIME {
        (800, SHORTEST_CUTOFF, 2048)
    } else if modulus <= 61 {
        // Quadratic methods with delayed reductions are fast here.
        (450, 800, 4096)
    } else if modulus >= word::MAXIMUM_MODULUS {
        // Without one-word rows the quadratic methods cost seven times as much.
        (150, 400, 750)
    } else {
        match transform::residue_primes_beyond_own(modulus) {
            0 => (320, 128, 3000),
            1 => (450, 256, 4096),
            2 => (800, 450, 6500),
            _ => (1000, 400, 12_000),
        }
    };
    Cutoffs {
        newton,
        extended,
        gcd,
    }
}

pub(super) fn product(a: &Poly, b: &Poly, run: &Run) -> Result<Poly> {
    let modulus = a.modulus();
    let (x, y) = (a.coefficients(), b.coefficients());
    let (short, long) = (x.len().min(y.len()), x.len().max(y.len()));
    if short == 0 {
        return Ok(Poly::zero(modulus));
    }
    // For small moduli the convolution has a cheaper field of its own.
    let mut product = convolution::multiply(x, y, modulus.value(), run)?;
    if product.is_none() {
        if !transform::prefers_residues(short, long, modulus.value()) {
            return a.multiply(b, run);
        }
        product = transform::multiply_residues(x, y, modulus.value(), run)?;
    }
    if let Some(mut coefficients) = product {
        coefficients.truncate(super::normalized_length(&coefficients));
        return Ok(Poly::from_normalized(modulus, coefficients));
    }
    let left = a.to_symmetric_integer_polynomial();
    let right = b.to_symmetric_integer_polynomial();
    let value = left.multiply_fast(&right, run)?;
    Ok(Poly::from_integer_polynomial(&value, modulus))
}

fn prefix(p: &Poly, n: usize) -> Poly {
    Poly::new(
        p.modulus(),
        p.coefficients()[..n.min(p.coefficients().len())].to_vec(),
    )
}

fn high(p: &Poly, n: usize) -> Poly {
    if let Some(c) = p.coefficients().get(n..) {
        Poly::from_normalized(p.modulus(), c.to_vec())
    } else {
        Poly::zero(p.modulus())
    }
}

fn reversed(p: &Poly, n: usize) -> Poly {
    Poly::new(
        p.modulus(),
        p.coefficients().iter().rev().take(n).copied().collect(),
    )
}

/// `(quotient, remainder)` for a dividend at least as long as the divisor,
/// or `None` when the quadratic method for a general modulus is the best.
pub(super) fn divide(a: &Poly, b: &Poly, run: &Run) -> Result<Option<(Poly, Poly)>> {
    let m = a.modulus();
    let length = a.coefficients().len() + 1 - b.coefficients().len();
    let short = b.coefficients().len().min(length);
    if short < SHORTEST_CUTOFF || short < cutoffs(m.value()).newton {
        if m.value() == crate::univariate::GCD_TRANSFORM_PRIME
            && b.coefficients().len() * length >= 100
        {
            return divide_native(a, b, run).map(Some);
        }
        return Ok(None);
    }
    let k = a.coefficients().len() - b.coefficients().len() + 1;
    let inv = m
        .inverse(b.leading_coefficient())
        .ok_or(PolynomialError::NotInvertible)?;
    let rev = reversed(b, k);
    let mut reciprocal = Poly::constant(m, inv);
    let two = Poly::constant(m, 2);
    let mut n = 1usize;
    while n < k {
        run.check()?;
        n = n.saturating_mul(2).min(k);
        let t = prefix(&product(&prefix(&rev, n), &reciprocal, run)?, n);
        reciprocal = prefix(&product(&reciprocal, &two.subtract(&t)?, run)?, n);
    }
    let reversed_quotient = prefix(&product(&reversed(a, k), &reciprocal, run)?, k);
    // Reverse with the original precision, not the normalized length.
    let quotient = Poly::new(
        m,
        (0..k)
            .rev()
            .map(|i| reversed_quotient.coefficient(i))
            .collect(),
    );
    let remainder = a.subtract(&product(b, &quotient, run)?)?;
    debug_assert!(remainder.degree() < b.degree());
    Ok(Some((quotient, remainder)))
}

/// Short long-division steps in the native transform field. Centered
/// coefficients keep each multiply-subtract in a signed 32-bit word and
/// let the field reduction use 2^16 = -1 rather than a generic modulus.
fn divide_native(a: &Poly, b: &Poly, run: &Run) -> Result<(Poly, Poly)> {
    use convolution::{center, fold_native, native_mul};
    let m = a.modulus();
    let Some(degree) = b.degree() else {
        return Err(PolynomialError::DivisionByZero);
    };
    if a.coefficients().len() < b.coefficients().len() {
        return Ok((Poly::zero(m), a.clone()));
    }
    let inverse = center(
        m.inverse(b.leading_coefficient())
            .ok_or(PolynomialError::NotInvertible)? as i32,
    );
    let mut remainder: Vec<_> = a.coefficients().iter().map(|&c| center(c as i32)).collect();
    let divisor: Vec<_> = b.coefficients()[..degree]
        .iter()
        .map(|&c| center(c as i32))
        .collect();
    let canonical =
        |c: i32| (c + i32::from(c < 0) * crate::univariate::GCD_TRANSFORM_PRIME as i32) as u64;
    let mut quotient = vec![0; remainder.len() - degree];
    for (step, out) in quotient.iter_mut().enumerate().rev() {
        run.check()?;
        let top = remainder.pop().expect("nonempty dividend");
        if top != 0 {
            let q = native_mul(top, inverse);
            *out = canonical(q);
            for (r, &b) in remainder[step..].iter_mut().zip(&divisor) {
                *r = fold_native(*r - q * b);
            }
        }
    }
    let normalize = |mut coefficients: Vec<u64>| {
        coefficients.truncate(super::normalized_length(&coefficients));
        Poly::from_normalized(m, coefficients)
    };
    Ok((
        normalize(quotient),
        normalize(remainder.into_iter().map(canonical).collect()),
    ))
}

struct Matrix([[Poly; 2]; 2]);

impl Matrix {
    fn identity(modulus: Modulus) -> Self {
        let one = Poly::constant(modulus, 1);
        let zero = Poly::zero(modulus);
        Self([[one.clone(), zero.clone()], [zero, one]])
    }

    fn step(self, q: &Poly, run: &Run) -> Result<Self> {
        let [[a, b], [c, d]] = self.0;
        let u = a.subtract(&product(q, &c, run)?)?;
        let v = b.subtract(&product(q, &d, run)?)?;
        Ok(Self([[c, d], [u, v]]))
    }

    fn batch<const C: usize>(
        &self,
        right: [[&Poly; 2]; C],
        run: &Run,
    ) -> Result<Option<[[Poly; 2]; C]>> {
        let modulus = self.0[0][0].modulus();
        if modulus.value() != crate::univariate::GCD_TRANSFORM_PRIME {
            return Ok(None);
        }
        let left = self
            .0
            .each_ref()
            .map(|row| row.each_ref().map(Poly::coefficients));
        let right = right.map(|column| column.map(Poly::coefficients));
        let mut lengths = left.iter().chain(&right).flatten().map(|p| p.len());
        let first = lengths.next().unwrap_or(0);
        let (short, long) =
            lengths.fold((first, first), |(low, high), n| (low.min(n), high.max(n)));
        // Don't pad many tiny products to the size of one wide product.
        if short < 128 || long > 4 * short || long > 1 << 16 {
            return Ok(None);
        }
        let normalize = |mut values: Vec<u64>| {
            values.truncate(super::normalized_length(&values));
            Poly::from_normalized(modulus, values)
        };
        Ok(convolution::matrix_product(left, right, run)?
            .map(|columns| columns.map(|column| column.map(normalize))))
    }

    fn apply(&self, a: &Poly, b: &Poly, run: &Run) -> Result<(Poly, Poly)> {
        if let Some([[a, b]]) = self.batch([[a, b]], run)? {
            return Ok((a, b));
        }
        let row = |[u, v]: &[Poly; 2]| product(u, a, run)?.add(&product(v, b, run)?);
        Ok((row(&self.0[0])?, row(&self.0[1])?))
    }

    fn compose(&self, right: &Self, run: &Run) -> Result<Self> {
        let [[a, b], [c, d]] = right.0.each_ref();
        if let Some([[a, c], [b, d]]) = self.batch([[a, c], [b, d]], run)? {
            return Ok(Self([[a, b], [c, d]]));
        }
        let (a, c) = self.apply(a, c, run)?;
        let (b, d) = self.apply(b, d, run)?;
        Ok(Self([[a, b], [c, d]]))
    }
}

/// The transformation up to (and including) the first remainder below
/// half the degree of `a`, with `deg a > deg b`.
fn half(a: &Poly, b: &Poly, run: &Run) -> Result<Matrix> {
    run.check()?;
    let degree = a.degree().expect("nonzero dividend");
    let middle = degree.div_ceil(2);
    let mut mat = Matrix::identity(a.modulus());
    if b.degree().is_none_or(|d| d < middle) {
        return Ok(mat);
    }
    if degree <= HALF_CUTOFF {
        let (mut a, mut b) = (a.clone(), b.clone());
        while b.degree().is_some_and(|d| d >= middle) {
            let (q, r) = a.divide_with_remainder(&b, run)?;
            mat = mat.step(&q, run)?;
            (a, b) = (b, r);
        }
        return Ok(mat);
    }
    mat = half(&high(a, middle), &high(b, middle), run)?;
    let (c, d) = mat.apply(a, b, run)?;
    let Some(degree_d) = d.degree().filter(|&n| n >= middle) else {
        return Ok(mat);
    };
    let (q, e) = c.divide_with_remainder(&d, run)?;
    mat = mat.step(&q, run)?;
    if e.degree().is_none_or(|n| n < middle) {
        return Ok(mat);
    }
    let shift = 2 * middle - degree_d;
    half(&high(&d, shift), &high(&e, shift), run)?.compose(&mat, run)
}

pub(super) fn gcd(a: &Poly, b: &Poly, run: &Run) -> Result<Poly> {
    let (mut a, mut b) = if a.degree() >= b.degree() {
        (a.clone(), b.clone())
    } else {
        (b.clone(), a.clone())
    };
    let cutoff = cutoffs(a.modulus().value()).gcd;
    while let Some(d) = b.degree() {
        run.check()?;
        let n = a.degree().expect("degree order");
        if n < cutoff {
            return a.gcd_only(&b, run);
        }
        if d >= n.div_ceil(2) && d < n {
            (a, b) = half(&a, &b, run)?.apply(&a, &b, run)?;
            if b.is_zero() {
                break;
            }
        }
        let (_, r) = a.divide_with_remainder(&b, run)?;
        (a, b) = (b, r);
    }
    a.make_monic()
}

/// `(g, s, t)` with `g` the monic gcd and `s a + t b = g`: the matrices of
/// the half-GCD blocks and of the steps between them multiply to the one
/// that takes `(a, b)` to `(g', 0)`, whose first row holds the cofactors.
/// The quotients are those of Euclid's algorithm, so the cofactors are too.
pub(super) fn extended_gcd(a: &Poly, b: &Poly, run: &Run) -> Result<(Poly, Poly, Poly)> {
    let swapped = a.degree() < b.degree();
    let (mut x, mut y) = if swapped {
        (b.clone(), a.clone())
    } else {
        (a.clone(), b.clone())
    };
    let mut total = Matrix::identity(a.modulus());
    while let Some(d) = y.degree() {
        run.check()?;
        let n = x.degree().expect("degree order");
        if d >= n.div_ceil(2) && d < n {
            let block = half(&x, &y, run)?;
            (x, y) = block.apply(&x, &y, run)?;
            total = block.compose(&total, run)?;
            if y.is_zero() {
                break;
            }
        }
        let (q, r) = x.divide_with_remainder(&y, run)?;
        total = total.step(&q, run)?;
        (x, y) = (y, r);
    }
    let Some(inverse) = a.modulus().inverse(x.leading_coefficient()) else {
        // Both inputs are zero.
        return Ok((x.clone(), x.clone(), x));
    };
    let [[s, t], _] = total.0;
    let (s, t) = if swapped { (t, s) } else { (s, t) };
    Ok((x.scale(inverse), s.scale(inverse), t.scale(inverse)))
}

/// On a wide degree-preserving image, reuse the last row when one
/// half-GCD block reaches zero. That row is a scalar multiple of the
/// input cofactors in reverse order, with opposite signs. If the block
/// stops sooner, keep reducing from its resulting pair as usual.
pub(super) fn gcd_with_relation(
    left: &Poly,
    right: &Poly,
    run: &Run,
) -> Result<(Poly, Option<[Poly; 2]>)> {
    let swapped = left.degree() < right.degree();
    let (a, b) = if swapped {
        (right, left)
    } else {
        (left, right)
    };
    let Some(high) = a.degree() else {
        return Ok((a.clone(), None));
    };
    let (a, b, initial) = if a.degree() == b.degree() {
        let (q, r) = a.divide_with_remainder(b, run)?;
        (b.clone(), r, Some(q))
    } else {
        (a.clone(), b.clone(), None)
    };
    if b.degree().is_none_or(|n| n < high.div_ceil(2)) {
        return Ok((gcd(&a, &b, run)?, None));
    }
    let transform = half(&a, &b, run)?;
    let (c, d) = transform.apply(&a, &b, run)?;
    if !d.is_zero() {
        return Ok((gcd(&c, &d, run)?, None));
    }
    let [u, v] = transform.0.into_iter().nth(1).expect("two rows");
    let [u, v] = if let Some(q) = initial {
        let u = u.subtract(&product(&v, &q, run)?)?;
        [v, u]
    } else {
        [u, v]
    };
    Ok((c.make_monic()?, Some(if swapped { [v, u] } else { [u, v] })))
}
