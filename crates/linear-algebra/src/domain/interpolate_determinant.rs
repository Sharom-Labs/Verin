//! Exact determinant of a large matrix over ℚ[x]. After row denominator
//! clearing, recover the coefficient vector over distinct prime fields and
//! use a coefficient bound to decide when the signed CRT lift is unique.
//! Affine pencils use a characteristic polynomial when the leading matrix
//! is invertible; other images evaluate and interpolate.

use verin_execution::{Interrupt, Run, map_in_order};
use verin_kernel::{Error, Integer};
use verin_number_theory::{is_prime_u64, remainder_u64};

use super::{Gaussian, Wide, polynomial::Polynomial};
use crate::exact::multimodular::{garner::Garner, pencil, word};

/// Avoid a quadratic interpolation on very high-degree sparse inputs.
pub(super) const MAX_DEGREE: usize = 512;

/// Integer entries prepared once for evaluation and the CRT bound.
pub(super) struct Evaluation {
    n: usize,
    terms: Vec<(usize, Integer)>,
    offsets: Vec<usize>,
    max_power: usize,
    pub(super) prime_count: usize,
}

impl Evaluation {
    pub(super) fn new(n: usize, entries: &[Polynomial], run: &Run) -> Result<Self, Error> {
        let mut terms = Vec::new();
        let mut offsets = vec![0];
        let mut max_power = 0;
        let mut bits = 0;
        for row in entries.chunks_exact(n) {
            run.check()?;
            let mut squares = Integer::ZERO;
            for entry in row {
                let mut norm = Integer::ZERO;
                // In a one-variable layout the exponent is the key.
                for (power, coefficient) in &entry.terms {
                    debug_assert!(coefficient.is_real());
                    let value = coefficient.re.to_integer();
                    norm = norm.add(&value.abs());
                    max_power = max_power.max(*power as usize);
                    terms.push((*power as usize, value));
                }
                offsets.push(terms.len());
                squares = squares.add(&norm.multiply(&norm, run)?);
            }
            if squares.is_zero() {
                return Ok(Self {
                    n,
                    terms,
                    offsets,
                    max_power,
                    prime_count: 0,
                });
            }
            // On |x|=1 each entry is bounded by its coefficient 1-norm.
            // Hadamard and the coefficient bound on the unit circle then give
            // |[x^j]det| < 2^bits for every j.
            bits += squares.bit_length().div_ceil(2);
        }
        // Distinct primes > 2^30. Enough for moduli product > 2 * bound.
        let prime_count = (bits + 1).div_ceil(30) as usize;
        Ok(Self {
            n,
            terms,
            offsets,
            max_power,
            prime_count,
        })
    }

    pub(super) fn determinant(
        &self,
        degree: usize,
        run: &Run,
    ) -> Result<Option<Polynomial>, Error> {
        if self.prime_count == 0 {
            return Ok(Some(Polynomial::zero()));
        }
        // Garner reconstruction is quadratic in the number of primes.
        if self.prime_count > 256 {
            return Ok(None);
        }
        let Some(primes) = self.primes(|_| true, run)? else {
            return Ok(None);
        };
        let images = map_in_order(run, &primes, |_, &p| {
            self.determinant_image(degree, p as u32, run)
        })?;
        let crt = Garner::new(&primes, run)?;
        Ok(Some(lift(
            &crt,
            degree,
            |prime, power| images[prime][power],
            run,
        )?))
    }

    pub(super) fn primes(
        &self,
        keep: impl Fn(u64) -> bool,
        run: &Run,
    ) -> Result<Option<Vec<u64>>, Interrupt> {
        let mut primes = Vec::with_capacity(self.prime_count);
        for p in ((1u64 << 30)..=(i32::MAX as u64)).rev().step_by(2) {
            if primes.len() == self.prime_count {
                break;
            }
            run.check()?;
            if is_prime_u64(p) && keep(p) {
                primes.push(p);
            }
        }
        Ok((primes.len() == self.prime_count).then_some(primes))
    }

    fn determinant_image(&self, degree: usize, p: u32, run: &Run) -> Result<Vec<u32>, Interrupt> {
        let mut field = self.reduce(p);
        let mut matrix = vec![0; self.n * self.n];
        if self.max_power == 1 && degree == self.n {
            let mut linear = vec![0; matrix.len()];
            for ((constant, linear), span) in matrix
                .iter_mut()
                .zip(&mut linear)
                .zip(self.offsets.windows(2))
            {
                for &(power, coefficient) in &field.terms[span[0]..span[1]] {
                    if power == 0 {
                        *constant = coefficient;
                    } else {
                        *linear = coefficient;
                    }
                }
            }
            if let Some(polynomial) = pencil::determinant(&mut matrix, &mut linear, self.n, p, run)?
            {
                return Ok(polynomial);
            }
        }
        let mut values = Vec::with_capacity(degree + 1);
        for point in 0..=degree as u32 {
            field.at(point, &mut matrix);
            values.push(word::determinant(&mut matrix, self.n, p, run)?);
        }
        newton(values, p, run)
    }

    pub(super) fn reduce(&self, p: u32) -> Image<'_> {
        Image {
            p,
            terms: self
                .terms
                .iter()
                .map(|(e, c)| (*e, remainder_u64(c, u64::from(p)) as u32))
                .collect(),
            offsets: &self.offsets,
            powers: vec![word::Multiplier::new(1, p); self.max_power + 1],
        }
    }
}

pub(super) struct Image<'a> {
    p: u32,
    terms: Vec<(usize, u32)>,
    offsets: &'a [usize],
    powers: Vec<word::Multiplier>,
}

impl Image<'_> {
    pub(super) fn at(&mut self, point: u32, matrix: &mut [u32]) {
        let mut power = 1;
        for multiplier in &mut self.powers[1..] {
            power = word::multiply(power, point, self.p);
            *multiplier = word::Multiplier::new(power, self.p);
        }
        for (target, range) in matrix.iter_mut().zip(self.offsets.windows(2)) {
            let mut value = 0;
            for &(power, coefficient) in &self.terms[range[0]..range[1]] {
                value = word::add(value, self.powers[power].apply(coefficient, self.p), self.p);
            }
            *target = value;
        }
    }
}

pub(super) fn lift(
    crt: &Garner,
    degree: usize,
    residue: impl Fn(usize, usize) -> u32,
    run: &Run,
) -> Result<Polynomial, Interrupt> {
    let mut terms = Vec::with_capacity(degree + 1);
    for power in (0..=degree).rev() {
        let coefficient = crt.reconstruct(|index| u64::from(residue(index, power)), run)?;
        if !coefficient.is_zero() {
            terms.push((
                power as u64,
                Gaussian {
                    re: Wide::from_integer(&coefficient),
                    im: Wide::ZERO,
                },
            ));
        }
    }
    Ok(Polynomial { terms })
}

/// Divided differences at 0, 1, …; then Horner in the Newton basis.
fn newton(mut differences: Vec<u32>, p: u32, run: &Run) -> Result<Vec<u32>, Interrupt> {
    let mut coefficients = Vec::with_capacity(differences.len());
    coefficients.push(differences[0]);
    for order in 1..differences.len() {
        run.check()?;
        let inverse = word::Multiplier::new(word::inverse(order as u32, p), p);
        for index in 0..differences.len() - order {
            let difference = word::subtract(differences[index + 1], differences[index], p);
            differences[index] = inverse.apply(difference, p);
        }
        coefficients.push(differences[0]);
    }
    let leading = coefficients.pop().expect("at least one sample");
    let mut result = Vec::with_capacity(differences.len());
    result.push(leading);
    for (point, constant) in coefficients.into_iter().enumerate().rev() {
        run.check()?;
        let multiplier = word::Multiplier::new(word::subtract(0, point as u32, p), p);
        result.push(*result.last().expect("start with a coefficient"));
        for j in (1..result.len() - 1).rev() {
            result[j] = word::add(result[j - 1], multiplier.apply(result[j], p), p);
        }
        result[0] = word::add(constant, multiplier.apply(result[0], p), p);
    }
    Ok(result)
}
