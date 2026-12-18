//! Zassenhaus recombination, in increasing subset cardinality. The first
//! divisor found cannot split: a proper factor would have used fewer leaves.
//! After removing it, previously exhausted smaller sizes stay exhausted.

use super::{IrreducibilityEvidence, Piece, lift, prime};
use crate::{IntegerPolynomial, PolynomialError};
use verin_arithmetic::Integer;
use verin_execution::Run;

/// Advance a fixed-size combination without a machine-word mask limit.
fn advance(indices: &mut [usize], count: usize, run: &Run) -> Result<bool, PolynomialError> {
    for position in (0..indices.len()).rev() {
        run.check()?;
        if indices[position] < count - indices.len() + position {
            indices[position] += 1;
            for next in position + 1..indices.len() {
                run.check()?;
                indices[next] = indices[next - 1] + 1;
            }
            return Ok(true);
        }
    }
    Ok(false)
}

struct Search<'a> {
    modulus: Integer,
    possible: &'a [bool],
    leaves: Vec<IntegerPolynomial>,
    remaining: IntegerPolynomial,
}

impl Search<'_> {
    /// A subset for an integral factor G lifts to G/lc(G). Multiply by
    /// lc(remaining) before centering: lc(G) divides that number, so the
    /// result is integral and its constant divides lc(remaining)*remaining(0).
    fn plausible(&self, indices: &[usize], run: &Run) -> Result<bool, PolynomialError> {
        let mut degree = 0;
        for &index in indices {
            run.check()?;
            degree += self.leaves[index].degree().expect("monic lift");
        }
        let complement = self.remaining.degree().unwrap() - degree;
        if !self.possible[degree] || !self.possible[complement] {
            return Ok(false);
        }
        let leading = self.remaining.leading_coefficient();
        let mut constant = leading.clone();
        for &index in indices {
            run.check()?;
            constant = lift::centered(
                &constant.multiply(&self.leaves[index].coefficient(0), run)?,
                &self.modulus,
                run,
            )?;
        }
        // The factor x was removed before lifting.
        if constant.is_zero() {
            return Ok(false);
        }
        let scaled = self.remaining.coefficient(0).multiply(&leading, run)?;
        Ok(scaled.divide_floor(&constant, run)?.1.is_zero())
    }

    fn extract(
        &mut self,
        indices: &[usize],
        run: &Run,
    ) -> Result<Option<IntegerPolynomial>, PolynomialError> {
        if !self.plausible(indices, run)? {
            return Ok(None);
        }
        let mut candidate = IntegerPolynomial::constant(self.remaining.leading_coefficient());
        for &index in indices {
            run.check()?;
            candidate = lift::reduce(
                &candidate.multiply(&self.leaves[index], run)?,
                &self.modulus,
                run,
            )?;
        }
        let primitive = candidate.primitive_part(run)?;
        match self.remaining.divide_exact(&primitive, run) {
            Err(PolynomialError::NotDivisible) => return Ok(None),
            Err(failure) => return Err(failure),
            Ok(quotient) => self.remaining = quotient,
        }
        for &index in indices.iter().rev() {
            run.check()?;
            self.leaves.remove(index);
        }
        Ok(Some(primitive))
    }

    fn find(
        &mut self,
        size: usize,
        run: &Run,
    ) -> Result<Option<IntegerPolynomial>, PolynomialError> {
        let mut indices: Vec<_> = (0..size).collect();
        loop {
            run.check()?;
            // Of equal-sized complementary subsets try only the one with leaf zero.
            if size * 2 == self.leaves.len() && indices[0] != 0 {
                return Ok(None);
            }
            if let Some(divisor) = self.extract(&indices, run)? {
                return Ok(Some(divisor));
            }
            if !advance(&mut indices, self.leaves.len(), run)? {
                return Ok(None);
            }
        }
    }
}

fn evidence(prime: u64, count: usize, primes: &[u64]) -> IrreducibilityEvidence {
    if count == 1 {
        IrreducibilityEvidence::Modular { prime }
    } else {
        IrreducibilityEvidence::Recombination {
            prime,
            modular_factors: count,
            degree_primes: primes.to_vec(),
        }
    }
}

pub(super) fn split(
    input: IntegerPolynomial,
    run: &Run,
    mut progress: Option<&mut super::Progress<'_>>,
) -> Result<Vec<Piece>, PolynomialError> {
    let reduction = prime::choose(&input, run)?;
    let prime = reduction.factors[0].modulus().value();
    if reduction.factors.len() == 1 {
        return Ok(vec![(input, IrreducibilityEvidence::Modular { prime })]);
    }
    if !reduction.possible[1..reduction.possible.len() - 1].contains(&true) {
        return Ok(vec![(
            input,
            IrreducibilityEvidence::DegreePatterns {
                primes: reduction.primes,
            },
        )]);
    }
    let (modulus, leaves) = lift::lift(&input, &reduction.factors, run)?;
    let mut search = Search {
        modulus,
        leaves,
        possible: &reduction.possible,
        remaining: input,
    };
    let mut pieces = Vec::new();
    let mut size = 1;
    while size <= search.leaves.len() / 2 {
        run.check()?;
        if let Some(divisor) = search.find(size, run)? {
            if let Some(progress) = progress.as_deref_mut() {
                progress(&divisor, &search.remaining);
            }
            pieces.push((divisor, evidence(prime, size, &reduction.primes)));
        } else {
            size += 1;
        }
    }
    pieces.push((
        search.remaining,
        evidence(prime, search.leaves.len(), &reduction.primes),
    ));
    Ok(pieces)
}
