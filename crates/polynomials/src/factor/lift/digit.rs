use crate::{ModularPolynomial, PolynomialError};
use verin_execution::Run;

use super::packed;

// Fixed correction map modulo p. Delaying reduction allows packed word
// updates: even product and division together contribute at most 8192
// terms smaller than p² to a coefficient in the selected degree range.
pub(super) struct Digit {
    p: u32,
    cofactor: Vec<u32>,
    divisor_tail: Vec<u32>,
    reciprocal: Vec<u32>,
}

#[derive(Default)]
pub(super) struct Workspace {
    work: Vec<u32>,
    high: Vec<u32>,
    quotient: Vec<u32>,
    subtrahend: Vec<u32>,
}

impl Digit {
    pub(super) fn new(
        cofactor: &ModularPolynomial,
        divisor: &ModularPolynomial,
        error_len: usize,
        run: &Run,
    ) -> Result<Self, PolynomialError> {
        let coeff = |p: &ModularPolynomial| p.coefficients().iter().map(|&c| c as u32).collect();
        let mut divisor_tail: Vec<_> = coeff(divisor);
        divisor_tail.pop();
        let cofactor = coeff(cofactor);
        let p = divisor.modulus().value() as u32;
        let quotient_len = (error_len + cofactor.len() - 1).saturating_sub(divisor_tail.len());
        let reciprocal = if divisor_tail.len().min(quotient_len) >= 192 {
            inverse_reversed(&divisor_tail, quotient_len, p, run)?
        } else {
            Vec::new()
        };
        Ok(Self {
            p,
            cofactor,
            divisor_tail,
            reciprocal,
        })
    }

    pub(super) fn add(
        &self,
        error: &[u32],
        output: &mut [u64],
        place: u64,
        scratch: &mut Workspace,
        run: &Run,
    ) -> Result<(), PolynomialError> {
        let Workspace {
            work,
            high,
            quotient,
            subtrahend,
        } = scratch;
        work.clear();
        work.resize(error.len() + self.cofactor.len() - 1, 0);
        if self.cofactor.len().min(error.len()) >= 128 {
            packed::multiply_digits(&self.cofactor, error, self.p, work, run)?;
        } else {
            for (i, &a) in self.cofactor.iter().enumerate() {
                run.check()?;
                for (slot, &b) in work[i..].iter_mut().zip(error) {
                    *slot += a * b;
                }
            }
        }
        if !self.reciprocal.is_empty() {
            // Reverse the high coefficients to obtain the quotient, then
            // subtract its product with the divisor in just the low part.
            let degree = self.divisor_tail.len();
            let len = self.reciprocal.len();
            high.clear();
            high.extend(work[degree..].iter().rev().map(|&c| c % self.p));
            quotient.resize(len, 0);
            packed::multiply_digits(high, &self.reciprocal, self.p, quotient, run)?;
            quotient.reverse();
            for c in quotient.iter_mut() {
                *c %= self.p;
            }
            subtrahend.resize(degree, 0);
            packed::multiply_digits(quotient, &self.divisor_tail, self.p, subtrahend, run)?;
            for (slot, &subtract) in work[..degree].iter_mut().zip(subtrahend.iter()) {
                *slot += self.p - subtract % self.p;
            }
            work.truncate(degree);
        }
        while work.len() > self.divisor_tail.len() {
            run.check()?;
            let top = work.pop().expect("nonempty correction") % self.p;
            if top != 0 {
                let offset = work.len() - self.divisor_tail.len();
                for (slot, &c) in work[offset..].iter_mut().zip(&self.divisor_tail) {
                    *slot += (self.p - top) * c;
                }
            }
        }
        for (slot, &digit) in output.iter_mut().zip(work.iter()) {
            *slot += u64::from(digit % self.p) * place;
        }
        Ok(())
    }
}

/// Invert the monic divisor from its leading end: R <- R * (2 - D * R).
/// Each update doubles the number of correct low coefficients.
fn inverse_reversed(
    divisor_tail: &[u32],
    len: usize,
    p: u32,
    run: &Run,
) -> Result<Vec<u32>, PolynomialError> {
    let reversed: Vec<_> = std::iter::once(1)
        .chain(divisor_tail.iter().rev().copied())
        .take(len)
        .collect();
    let mut reciprocal = vec![1];
    while reciprocal.len() < len {
        run.check()?;
        let size = (2 * reciprocal.len()).min(len);
        let mut difference = vec![0; size];
        packed::multiply_digits(
            &reversed[..size.min(reversed.len())],
            &reciprocal,
            p,
            &mut difference,
            run,
        )?;
        for (i, c) in difference.iter_mut().enumerate() {
            *c = (p + if i == 0 { 2 } else { 0 } - *c % p) % p;
        }
        let mut next = vec![0; size];
        packed::multiply_digits(&reciprocal, &difference, p, &mut next, run)?;
        for c in &mut next {
            *c %= p;
        }
        reciprocal = next;
    }
    Ok(reciprocal)
}
