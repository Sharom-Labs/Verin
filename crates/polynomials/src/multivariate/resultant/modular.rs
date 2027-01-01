//! A dense resultant via word-prime images, with a deterministic stopping
//! bound. The Sylvester determinant commutes with reduction. For coefficients
//! in Z[y], evaluate the two inputs at enough degree-preserving points to
//! determine that determinant as a polynomial in y before lifting.
//!
//! On |y|=1, each coefficient in x has absolute value at most its
//! coefficient one-norm in y. The Euclidean norm of each Sylvester row
//! is bounded by the Euclidean norm of this vector of one-norms. Hadamard
//! and the coefficient bound on the unit circle then bound each integer
//! coefficient of the resultant. Once the CRT modulus exceeds twice that
//! bound, its centered representative is unique, even for a zero result.

use verin_arithmetic::Integer;
use verin_execution::Run;
use verin_number_theory::{Modulus, remainder_u64};

use crate::primes::previous_prime;
use crate::{Monomial, MultivariateIntegerPolynomial as Polynomial, PolynomialError};

// Quadratic word remainders favor bounded dense inputs. The general PRS
// remains available for sparse, very high-degree, or more-parameter inputs.
const MAX_MAIN_DEGREE: usize = 4096;
const MAX_IMAGE_DEGREE: usize = 512;
const MAX_BOUND_BITS: u64 = 96_000;

pub(super) fn resultant(
    a: &[Polynomial],
    b: &[Polynomial],
    run: &Run,
) -> Result<Option<Polynomial>, PolynomialError> {
    let m = a.len() - 1;
    let n = b.len() - 1;
    let largest = m.max(n);
    if !(8..=MAX_MAIN_DEGREE).contains(&largest) || m.min(n) < 4 {
        return Ok(None);
    }
    if [a, b]
        .iter()
        .any(|f| f.iter().filter(|p| !p.is_zero()).count() < f.len() / 4)
    {
        return Ok(None);
    }
    let mut variable = None;
    let mut degrees = [0; 2];
    for (i, f) in [a, b].into_iter().enumerate() {
        for coefficient in f {
            run.check()?;
            for (term, _) in coefficient.terms() {
                for (index, &power) in term.exponents().iter().enumerate() {
                    if power == 0 {
                        continue;
                    }
                    if *variable.get_or_insert(index) != index {
                        return Ok(None);
                    }
                    degrees[i] = degrees[i].max(power as usize);
                }
            }
        }
    }
    if variable.is_none() && largest < 32 {
        return Ok(None);
    }
    let Some(degree) = n
        .checked_mul(degrees[0])
        .and_then(|d| m.checked_mul(degrees[1]).and_then(|e| d.checked_add(e)))
        .filter(|&d| d <= MAX_IMAGE_DEGREE)
    else {
        return Ok(None);
    };
    let bits = bound_bits(a, b, run)?;
    if bits > MAX_BOUND_BITS {
        return Ok(None);
    }

    let template = &a[0];
    let mut lifted = vec![Integer::ZERO; degree + 1];
    let mut product = Integer::ONE;
    // A product of two residues fits in a machine word. The main loop
    // never needs a double-word division.
    let mut candidate = (1 << 31) - 1;
    while product.bit_length() <= bits + 1 {
        run.check()?;
        let p = previous_prime(&mut candidate);
        let field = Modulus::new(p).expect("prime is nonzero");
        let Some(image) = image(a, b, variable, degree, field, run)? else {
            continue;
        };
        let inverse = field
            .inverse(remainder_u64(&product, p))
            .expect("distinct prime");
        for (current, residue) in lifted.iter_mut().zip(image) {
            let digit = mul(
                p,
                field.subtract(residue, remainder_u64(current, p)),
                inverse,
            );
            if digit != 0 {
                *current = current.add(&product.multiply(&Integer::from_u64(digit), run)?);
            }
        }
        product = product.multiply(&Integer::from_u64(p), run)?;
    }
    let (half, _) = product.divide_floor(&Integer::from_i64(2), run)?;
    let mut exponents = vec![0; template.variable_count()];
    let mut terms = Vec::with_capacity(lifted.len());
    for (power, value) in lifted.into_iter().enumerate().rev() {
        if value.is_zero() {
            continue;
        }
        if let Some(variable) = variable {
            exponents[variable] = power as u32;
        }
        let value = if value > half {
            value.subtract(&product)
        } else {
            value
        };
        terms.push((Monomial::from_slice(&exponents), value));
    }
    // Along a single variable the order is descending powers for any
    // supported monomial order.
    Ok(Some(Polynomial::from_sorted_terms(
        template.variable_count(),
        template.order(),
        terms,
    )))
}

/// Every integer coefficient of the resultant is at most two to this
/// power in absolute value, by Hadamard's inequality (see above; the
/// argument holds for several parameters on the product of unit circles).
pub(super) fn bound_bits(
    a: &[Polynomial],
    b: &[Polynomial],
    run: &Run,
) -> Result<u64, PolynomialError> {
    let mut bits = 0u64;
    for (f, rows) in [(a, b.len() - 1), (b, a.len() - 1)] {
        let mut squared_norm = Integer::ZERO;
        for coefficient in f {
            run.check()?;
            let mut norm = Integer::ZERO;
            for (_, value) in coefficient.terms() {
                norm = norm.add(&value.abs());
            }
            squared_norm = squared_norm.add(&norm.multiply(&norm, run)?);
        }
        bits = bits.saturating_add(squared_norm.bit_length().saturating_mul(rows as u64));
    }
    Ok(bits.div_ceil(2))
}

fn image(
    a: &[Polynomial],
    b: &[Polynomial],
    variable: Option<usize>,
    degree: usize,
    field: Modulus,
    run: &Run,
) -> Result<Option<Vec<u64>>, PolynomialError> {
    let p = field.value();
    let Some(variable) = variable else {
        let reduce = |f: &[Polynomial]| -> Vec<u64> {
            f.iter()
                .map(|c| c.terms().first().map_or(0, |(_, v)| remainder_u64(v, p)))
                .collect()
        };
        let mut a = reduce(a);
        let mut b = reduce(b);
        if a.last() == Some(&0) || b.last() == Some(&0) {
            return Ok(None);
        }
        return Ok(Some(vec![field_resultant(&mut a, &mut b, field, run)?]));
    };
    let reduce = |f: &[Polynomial]| -> Vec<Vec<(u32, u64)>> {
        f.iter()
            .map(|c| {
                c.terms()
                    .iter()
                    .filter_map(|(m, v)| {
                        let r = remainder_u64(v, p);
                        (r != 0).then_some((m.exponents()[variable], r))
                    })
                    .collect()
            })
            .collect()
    };
    let a = reduce(a);
    let b = reduce(b);
    if a.last().is_none_or(Vec::is_empty) || b.last().is_none_or(Vec::is_empty) {
        return Ok(None);
    }
    let mut left = Vec::with_capacity(a.len());
    let mut right = Vec::with_capacity(b.len());
    let mut powers = vec![1; degree + 1];
    let mut result = vec![0; degree + 1];
    let mut basis = vec![1]; // product of (y - point) over earlier points
    let evaluate = |poly: &[Vec<(u32, u64)>], powers: &[u64], target: &mut Vec<u64>| {
        target.clear();
        target.extend(poly.iter().map(|c| {
            c.iter().fold(0, |sum, &(k, v)| {
                field.add(sum, mul(p, v, powers[k as usize]))
            })
        }));
    };
    // Nonzero leading polynomials can rule out at most the sum of their
    // degrees. The prime is far larger than this whole point range.
    for point in 0..=(2 * degree) as u64 {
        run.check()?;
        for i in 1..powers.len() {
            powers[i] = mul(p, powers[i - 1], point);
        }
        evaluate(&a, &powers, &mut left);
        evaluate(&b, &powers, &mut right);
        if left.last() == Some(&0) || right.last() == Some(&0) {
            continue;
        }
        let value = field_resultant(&mut left, &mut right, field, run)?;
        let at = |terms: &[u64]| {
            terms
                .iter()
                .rev()
                .fold(0, |sum, &v| field.add(mul(p, sum, point), v))
        };
        let inverse = field.inverse(at(&basis)).expect("distinct points");
        let step = mul(
            p,
            field.subtract(value, at(&result[..basis.len()])),
            inverse,
        );
        for (slot, &c) in result.iter_mut().zip(&basis) {
            *slot = field.add(*slot, mul(p, step, c));
        }
        if basis.len() == degree + 1 {
            return Ok(Some(result));
        }
        basis.push(0);
        for i in (1..basis.len()).rev() {
            basis[i] = field.subtract(basis[i - 1], mul(p, point, basis[i]));
        }
        basis[0] = field.negate(mul(p, point, basis[0]));
    }
    Ok(None)
}

#[inline]
pub(super) fn mul(prime: u64, left: u64, right: u64) -> u64 {
    left * right % prime
}

/// Shoup's scaled reciprocal for a fixed multiplier modulo a prime below
/// 2^31. The approximate quotient is at most one short, so one conditional
/// subtraction finishes the reduction without a division in the row loop.
struct Scale {
    factor: u64,
    reciprocal: u64,
}

impl Scale {
    fn new(prime: u64, factor: u64) -> Self {
        Self {
            factor,
            reciprocal: (factor << 32) / prime,
        }
    }

    #[inline]
    fn apply(&self, prime: u64, value: u64) -> u64 {
        let quotient = (value * self.reciprocal) >> 32;
        let residue = value * self.factor - quotient * prime;
        if residue >= prime {
            residue - prime
        } else {
            residue
        }
    }
}

/// Euclidean resultant recurrence in the prime field. Both inputs are
/// nonzero. Reuse the two buffers and discard the quotient at every step.
pub(super) fn field_resultant(
    a: &mut Vec<u64>,
    b: &mut Vec<u64>,
    field: Modulus,
    run: &Run,
) -> Result<u64, PolynomialError> {
    let p = field.value();
    let mut result = 1;
    if a.len() < b.len() {
        if a.len().is_multiple_of(2) && b.len().is_multiple_of(2) {
            result = p - 1;
        }
        std::mem::swap(a, b);
    }
    while let Some((&lead, lower)) = b.split_last() {
        run.check()?;
        let m = a.len() - 1;
        let n = lower.len();
        if n == 0 {
            return Ok(mul(p, result, field.power(lead, m as u64)));
        }
        let inverse = field.inverse(lead).expect("nonzero field element");
        if m == n + 1 {
            let q1 = Scale::new(p, mul(p, a[m], inverse));
            let q0 = Scale::new(
                p,
                mul(p, field.subtract(a[n], q1.apply(p, lower[n - 1])), inverse),
            );
            a.truncate(n);
            a[0] = field.subtract(a[0], q0.apply(p, lower[0]));
            for (slot, columns) in a[1..].iter_mut().zip(lower.windows(2)) {
                let sub = field.add(q1.apply(p, columns[0]), q0.apply(p, columns[1]));
                *slot = field.subtract(*slot, sub);
            }
        } else {
            while a.len() >= b.len() {
                let top = a.pop().expect("nonempty remainder");
                let shift = a.len() - n;
                if top != 0 {
                    let factor = Scale::new(p, mul(p, top, inverse));
                    for (slot, &coefficient) in a[shift..].iter_mut().zip(lower) {
                        *slot = field.subtract(*slot, factor.apply(p, coefficient));
                    }
                }
            }
        }
        while a.last() == Some(&0) {
            a.pop();
        }
        if a.is_empty() {
            return Ok(0);
        }
        let gap = m + 1 - a.len();
        let scale = if gap == 2 {
            mul(p, lead, lead)
        } else {
            field.power(lead, gap as u64)
        };
        result = mul(p, result, scale);
        if !m.is_multiple_of(2) && !n.is_multiple_of(2) {
            result = field.negate(result);
        }
        std::mem::swap(a, b);
    }
    Ok(0)
}
