//! Shape-position FGLM over word-size primes, for quotients too large for
//! exact Krylov elimination. Each prime gives the image of the reduced
//! lexicographic basis `{x_i - a_i(t), h(t)}` (`t` the last variable) from
//! the Krylov sequence of multiplication by `t`. Chinese remaindering and
//! rational reconstruction only propose a basis over the rationals; the
//! exact check in [`check`] decides it.

mod check;
mod program;

use std::collections::HashMap;

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;
use verin_number_theory::{Modulus, is_prime_u64, remainder_u64};

use crate::PolynomialError;

use super::super::coefficients::Integers;
use super::super::reduction::{Element, remove_content};
use super::super::sparse::Sparse;
use super::Basis;
use program::Program;

/// Images at primes where the Krylov matrix is singular before any image
/// is found. In shape position it is invertible over the rationals and
/// singular only at the few primes dividing its determinant, so a singular
/// word prime almost surely means the last variable does not separate the
/// zeros, and the general change of order applies. Declining is always
/// safe; it only gives up the faster route.
const SINGULAR_PRIMES: usize = 1;

/// `None` when the basis is not in shape position or the lift does not
/// settle; the caller keeps its general route.
pub(super) fn shape_basis(
    source: &[Element<Integer>],
    positions: &HashMap<Vec<u32>, usize>,
    generators: &[Sparse<Integer>],
    width: usize,
    run: &Run,
) -> Result<Option<Basis>, PolynomialError> {
    let Some(program) = Program::new(source, positions, width, run)? else {
        return Ok(None);
    };
    let dimension = positions.len();
    let mut lift = Lift::new(width - 1, dimension);
    let mut singular = 0;
    let mut next_prime = (1u64 << 31) - 1;
    let mut attempt = 2;
    // A reconstruction is first compared with the next prime's image; a
    // mismatch keeps lifting. Only a candidate that agrees goes to the
    // exact check, which alone decides.
    let mut pending: Option<Vec<Rational>> = None;
    while next_prime > 1 << 30 {
        run.check()?;
        while !is_prime_u64(next_prime) {
            next_prime -= 2;
        }
        let prime = next_prime;
        next_prime -= 2;
        if source
            .iter()
            .any(|g| remainder_u64(&g.polynomial.coefficients[0], prime) == 0)
        {
            continue;
        }
        let modulus = Modulus::new(prime).expect("prime modulus");
        let Some(image) = program.image(source, modulus, run)? else {
            if lift.primes == 0 {
                singular += 1;
                if singular == SINGULAR_PRIMES {
                    return Ok(None);
                }
            }
            continue;
        };
        if let Some(candidate) = pending.take() {
            if lift.matches(&candidate, &image, modulus) {
                return check::basis(&candidate, generators, width, dimension, run);
            }
        }
        lift.add(&image, modulus, run)?;
        if lift.primes >= attempt {
            attempt = lift.primes + lift.primes.div_ceil(4);
            pending = lift.reconstruct(run)?;
        }
    }
    Ok(None)
}

/// Coefficients of every row by increasing power of `t`: first `h` (monic,
/// `t^D` excluded), then each `x_i` (as `x_i - Σ a_ik t^k`).
struct Lift {
    dimension: usize,
    values: Vec<Integer>,
    modulus: Integer,
    primes: usize,
}

impl Lift {
    fn new(variables: usize, dimension: usize) -> Self {
        Self {
            dimension,
            values: vec![Integer::ZERO; variables * dimension],
            modulus: Integer::ONE,
            primes: 0,
        }
    }

    fn add(&mut self, image: &[u64], modulus: Modulus, run: &Run) -> Result<(), PolynomialError> {
        let p = modulus.value();
        let inverse = modulus
            .inverse(remainder_u64(&self.modulus, p))
            .expect("distinct primes");
        let step = Integer::from_u64(p);
        for (value, &residue) in self.values.iter_mut().zip(image) {
            let delta = modulus.subtract(residue, remainder_u64(value, p));
            if delta != 0 {
                let digit = Integer::from_u64(modulus.multiply(delta, inverse));
                *value = value.add(&self.modulus.multiply(&digit, run)?);
            }
        }
        self.modulus.multiply_assign(&step, run)?;
        self.primes += 1;
        Ok(())
    }

    fn matches(&self, candidate: &[Rational], image: &[u64], modulus: Modulus) -> bool {
        let p = modulus.value();
        candidate.iter().zip(image).all(|(q, &residue)| {
            let d = remainder_u64(q.denominator(), p);
            if d == 0 {
                return false;
            }
            modulus.multiply(residue, d) == remainder_u64(q.numerator(), p)
        })
    }

    /// Rational coefficients with one denominator per row, proposed when
    /// every numerator and the denominator fit half the modulus.
    fn reconstruct(&self, run: &Run) -> Result<Option<Vec<Rational>>, PolynomialError> {
        let bound = Integer::ONE.shift_left((self.modulus.bit_length() - 1) / 2);
        let half = self.modulus.shift_right_toward_zero(1);
        let mut result = Vec::with_capacity(self.values.len());
        for row in self.values.chunks(self.dimension) {
            run.check()?;
            let mut denominator = Integer::ONE;
            let mut at = 0;
            let mut tries = 0;
            let mut numerators = Vec::with_capacity(row.len());
            while at < row.len() {
                let mut value = row[at]
                    .multiply(&denominator, run)?
                    .divide_floor(&self.modulus, run)?
                    .1;
                if value > half {
                    value = value.subtract(&self.modulus);
                }
                if value.abs() < bound {
                    numerators.push(value);
                    at += 1;
                    continue;
                }
                // Learn this coefficient's denominator and start the row again.
                tries += 1;
                if tries > 8 {
                    return Ok(None);
                }
                let Some(q) = rational(&row[at], &self.modulus, &bound, run)? else {
                    return Ok(None);
                };
                let d = q.denominator();
                let gcd = denominator.gcd(d, run)?;
                denominator = denominator.divide_floor(&gcd, run)?.0.multiply(d, run)?;
                if denominator >= bound {
                    return Ok(None);
                }
                numerators.clear();
                at = 0;
            }
            for n in numerators {
                result.push(Rational::new(n, denominator.clone(), run)?);
            }
        }
        Ok(Some(result))
    }
}

/// The rational `r/s` with `|r|, |s| < bound` and `r ≡ s·residue`.
fn rational(
    residue: &Integer,
    modulus: &Integer,
    bound: &Integer,
    run: &Run,
) -> Result<Option<Rational>, PolynomialError> {
    let (mut r0, mut r) = (modulus.clone(), residue.clone());
    let (mut s0, mut s) = (Integer::ZERO, Integer::ONE);
    while &r >= bound {
        let (q, rem) = r0.divide_floor(&r, run)?;
        (r0, r) = (r, rem);
        let next = s0.subtract(&q.multiply(&s, run)?);
        (s0, s) = (s, next);
    }
    if s.is_zero() || &s.abs() >= bound {
        return Ok(None);
    }
    Ok(Some(Rational::new(r, s, run)?))
}

/// The candidate rows as primitive integer polynomials, in the order of
/// the reduced lexicographic basis: `x_1, …, x_{n-1}`, then `h`.
fn integer_rows(
    candidate: &[Rational],
    variables: usize,
    dimension: usize,
    width: usize,
    run: &Run,
) -> Result<Basis, PolynomialError> {
    let ring = Integers { run };
    let mut result = Vec::with_capacity(variables);
    let rows: Vec<_> = candidate.chunks(dimension).collect();
    for j in (1..variables).chain(0..1) {
        let row = rows[j];
        let mut denominator = Integer::ONE;
        for q in row {
            let d = q.denominator();
            if d != &Integer::ONE && d != &denominator {
                let gcd = denominator.gcd(d, run)?;
                denominator = denominator.divide_floor(&gcd, run)?.0.multiply(d, run)?;
            }
        }
        let (variable, degree) = if j == 0 {
            (width - 1, dimension as u32)
        } else {
            (j, 1)
        };
        let mut term = vec![0; width];
        term[0] = degree;
        term[variable] = degree;
        let mut poly = Sparse::with_capacity(width, dimension + 1);
        poly.push(&term, denominator.clone());
        term[variable] = 0;
        for (k, q) in row.iter().enumerate().rev() {
            if q.is_zero() {
                continue;
            }
            term[0] = k as u32;
            term[width - 1] = k as u32;
            let scale = denominator.divide_floor(q.denominator(), run)?.0;
            poly.push(&term, q.numerator().multiply(&scale, run)?.negate());
        }
        remove_content(&ring, &mut poly)?;
        result.push(poly);
    }
    Ok(result)
}
