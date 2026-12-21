//! Zassenhaus recombination, in increasing subset cardinality. The first
//! divisor found cannot split: a proper factor would have used fewer leaves.
//! After removing it, previously exhausted smaller sizes stay exhausted.

mod log_derivative;

use super::{IrreducibilityEvidence, Piece, composition, lift, prime};
use crate::{IntegerPolynomial, ModularPolynomial, PolynomialError};
use verin_arithmetic::Integer;
use verin_execution::Run;
use verin_number_theory::remainder_u64;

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

/// A bounded irreducibility attempt, without exhaustive recombination.
pub(super) fn certify(
    input: &IntegerPolynomial,
    run: &Run,
) -> Result<Option<IrreducibilityEvidence>, PolynomialError> {
    let reduction = prime::choose(input, None, run)?;
    let count = reduction.factors.len();
    let prime = reduction.factors[0].modulus().value();
    if count == 1 {
        return Ok(Some(evidence(prime, count, &reduction.primes)));
    }
    if !reduction.possible[1..reduction.possible.len() - 1].contains(&true) {
        return Ok(Some(IrreducibilityEvidence::DegreePatterns {
            primes: reduction.primes,
        }));
    }
    if log_derivative::excludes_every_split(input, &reduction.factors, &reduction.possible, run)? {
        return Ok(Some(evidence(prime, count, &reduction.primes)));
    }
    Ok(None)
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
    first: Option<ModularPolynomial>,
    run: &Run,
    progress: Option<&mut super::Progress<'_>>,
) -> Result<Vec<Piece>, PolynomialError> {
    let reduction = prime::choose(&input, first, run)?;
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
    split_with_reduction(
        input,
        &reduction.factors,
        &reduction.possible,
        &reduction.primes,
        run,
        progress,
        false,
    )
}

// A completely split image may come from a product of rational linear
// factors. Try all singleton lifts once before any subset search. Short
// precision is only a reconstruction guess: accept a complete split only
// if every division succeeds, and publish no progress on a failed guess.
fn trial_linear_factors(
    input: &IntegerPolynomial,
    factors: &[ModularPolynomial],
    possible: &[bool],
    run: &Run,
    progress: &mut Option<&mut super::Progress<'_>>,
) -> Result<Option<Vec<Piece>>, PolynomialError> {
    if !(8..=128).contains(&factors.len()) || input.degree() != Some(factors.len()) || !possible[1]
    {
        return Ok(None);
    }
    let bound = Integer::from_u64(1 << 20);
    let (modulus, leaves) = lift::lift_above(input, factors, &bound, run)?;
    let mut search = Search {
        modulus,
        possible,
        leaves,
        remaining: input.clone(),
    };
    let mut pieces = Vec::with_capacity(factors.len());
    let mut checkpoints = Vec::new();
    while search.leaves.len() > 1 {
        let Some(factor) = search.extract(&[search.leaves.len() - 1], run)? else {
            return Ok(None);
        };
        if progress.is_some() {
            checkpoints.push(search.remaining.clone());
        }
        pieces.push((factor, IrreducibilityEvidence::Linear));
    }
    if let Some(report) = progress.as_mut() {
        for ((factor, _), rest) in pieces.iter().zip(&checkpoints) {
            report(factor, rest)?;
        }
    }
    pieces.push((search.remaining, IrreducibilityEvidence::Linear));
    Ok(Some(pieces))
}

// Try a small lift before constructing a lift large enough to exclude every
// subset. A successful division proves a split but not irreducibility: use
// the corresponding subsets of the original reduction to finish each side.
fn trial_split(
    input: &IntegerPolynomial,
    factors: &[ModularPolynomial],
    possible: &[bool],
    run: &Run,
) -> Result<Option<TrialSplit>, PolynomialError> {
    if input.coefficients().len() < 49 || factors.len() > 32 {
        return Ok(None);
    }
    let bound = Integer::from_u64(1 << 20);
    let (modulus, leaves) = lift::lift_above(input, factors, &bound, run)?;
    let mut search = Search {
        modulus,
        leaves,
        possible,
        remaining: input.clone(),
    };
    let mut attempts = 0;
    for size in 1..=factors.len() / 2 {
        let mut indices: Vec<_> = (0..size).collect();
        loop {
            run.check()?;
            if size * 2 == factors.len() && indices[0] != 0 {
                break;
            }
            if attempts == 512 {
                return Ok(None);
            }
            attempts += 1;
            if let Some(left) = search.extract(&indices, run)? {
                return Ok(Some(TrialSplit::new(
                    left,
                    search.remaining,
                    factors,
                    &indices,
                )));
            }
            if !advance(&mut indices, factors.len(), run)? {
                break;
            }
        }
    }
    Ok(None)
}

struct TrialSplit {
    left: IntegerPolynomial,
    right: IntegerPolynomial,
    lf: Vec<ModularPolynomial>,
    rf: Vec<ModularPolynomial>,
    left_certified: bool,
    right_certified: bool,
}

impl TrialSplit {
    fn new(
        left: IntegerPolynomial,
        right: IntegerPolynomial,
        factors: &[ModularPolynomial],
        indices: &[usize],
    ) -> Self {
        let (mut lf, mut rf) = (Vec::new(), Vec::new());
        for (index, factor) in factors.iter().enumerate() {
            if indices.binary_search(&index).is_ok() {
                lf.push(factor.clone());
            } else {
                rf.push(factor.clone());
            }
        }
        Self {
            left,
            right,
            lf,
            rf,
            left_certified: false,
            right_certified: false,
        }
    }
}

fn split_from_masks(
    mut search: Search<'_>,
    masks: &[u64],
    factors: &[ModularPolynomial],
    run: &Run,
) -> Result<Option<TrialSplit>, PolynomialError> {
    let full = (1u64 << factors.len()) - 1;
    for &mask in masks {
        run.check()?;
        let indices: Vec<_> = (0..factors.len())
            .filter(|i| mask & (1 << i) != 0)
            .collect();
        if let Some(left) = search.extract(&indices, run)? {
            // Any proper divisor of either child was already a divisor of
            // the parent. Its mask or its complement must therefore be in
            // the complete filtered list. Reuse that exclusion proof.
            let certified = |part| {
                !masks.iter().any(|&candidate| {
                    [candidate, full ^ candidate]
                        .into_iter()
                        .any(|subset| subset != part && subset & part == subset)
                })
            };
            let mut split = TrialSplit::new(left, search.remaining, factors, &indices);
            split.left_certified = certified(mask);
            split.right_certified = certified(full ^ mask);
            return Ok(Some(split));
        }
    }
    Ok(None)
}

fn split_with_reduction(
    input: IntegerPolynomial,
    factors: &[ModularPolynomial],
    possible: &[bool],
    primes: &[u64],
    run: &Run,
    mut progress: Option<&mut super::Progress<'_>>,
    child: bool,
) -> Result<Vec<Piece>, PolynomialError> {
    let prime = factors[0].modulus().value();
    if factors.len() == 1 {
        return Ok(vec![(input, evidence(prime, 1, primes))]);
    }
    if let [first, _] = factors {
        // If there is a split, the integral factor belonging to the first
        // leaf has a scaled constant dividing lc(F) * F(0). This gives a
        // cheap rejection even before lifting, most useful at tiny height.
        let field = first.modulus();
        let leading = input.leading_coefficient();
        let residue = field.multiply(remainder_u64(&leading, prime), first.coefficient(0));
        let minimum = Integer::from_u64(residue.min(prime - residue));
        if minimum > input.coefficient(0).multiply(&leading, run)?.abs() {
            return Ok(vec![(input, evidence(prime, 2, primes))]);
        }
    }
    if let Some(pieces) = trial_linear_factors(&input, factors, possible, run, &mut progress)? {
        return Ok(pieces);
    }
    if factors.len() > 32
        && input.coefficients().len() <= 257
        && let Some(proof) = composition::certify(&input, run)?
    {
        return Ok(vec![(input, proof)]);
    }
    let mut trial = trial_split(&input, factors, possible, run)?;
    if trial.is_none()
        && let Some((search, masks)) =
            log_derivative::small_candidates(&input, factors, possible, run)?
    {
        if masks.is_empty() {
            return Ok(vec![(input, evidence(prime, factors.len(), primes))]);
        }
        trial = split_from_masks(search, &masks, factors, run)?;
    }
    if let Some(TrialSplit {
        left,
        right,
        lf,
        rf,
        left_certified,
        right_certified,
    }) = trial
    {
        // Child progress reports a remainder local to that child. Keep the
        // untouched right child in the reported remainder until its turn.
        let report_progress = progress.is_some();
        let mut report_left = |factor: &IntegerPolynomial, rest: &IntegerPolynomial| {
            if let Some(report) = progress.as_deref_mut() {
                let remaining = rest.multiply(&right, run)?;
                report(factor, &remaining)?;
            }
            Ok(())
        };
        let callback = report_progress.then_some(&mut report_left as &mut super::Progress<'_>);
        let mut pieces = if left_certified {
            vec![(left, evidence(prime, lf.len(), primes))]
        } else {
            split_with_reduction(left, &lf, possible, primes, run, callback, true)?
        };
        if let Some(report) = progress.as_deref_mut() {
            report(&pieces.last().expect("nonconstant split").0, &right)?;
        }
        if right_certified {
            pieces.push((right, evidence(prime, rf.len(), primes)));
        } else {
            pieces.extend(split_with_reduction(
                right, &rf, possible, primes, run, progress, true,
            )?);
        }
        return Ok(pieces);
    }
    let reduction;
    let (factors, possible, primes) = if child && input.coefficients().len() >= 49 {
        reduction = prime::choose(&input, None, run)?;
        if reduction.factors.len() == 1 {
            let prime = reduction.factors[0].modulus().value();
            return Ok(vec![(input, evidence(prime, 1, &reduction.primes))]);
        }
        if !reduction.possible[1..reduction.possible.len() - 1].contains(&true) {
            return Ok(vec![(
                input,
                IrreducibilityEvidence::DegreePatterns {
                    primes: reduction.primes,
                },
            )]);
        }
        if reduction.factors.len() <= factors.len() {
            (
                reduction.factors.as_slice(),
                reduction.possible.as_slice(),
                reduction.primes.as_slice(),
            )
        } else {
            (factors, possible, primes)
        }
    } else {
        (factors, possible, primes)
    };
    let prime = factors[0].modulus().value();
    let filter_bits = if log_derivative::applicable(input.degree().unwrap_or(0), factors.len()) {
        24
    } else {
        0
    };
    let (modulus, leaves) = lift::lift(&input, factors, filter_bits, run)?;
    let mut search = Search {
        modulus,
        leaves,
        possible,
        remaining: input,
    };
    let mut pieces = Vec::new();
    if let Some(mut filter) = log_derivative::Filter::new(&search, run)? {
        while let Some(candidates) = filter.subsets(run)? {
            let mut found = false;
            for mask in candidates {
                run.check()?;
                let indices: Vec<_> = (0..search.leaves.len())
                    .filter(|i| mask & (1 << i) != 0)
                    .collect();
                if let Some(divisor) = search.extract(&indices, run)? {
                    if let Some(progress) = progress.as_deref_mut() {
                        progress(&divisor, &search.remaining)?;
                    }
                    filter.remove(&indices);
                    pieces.push((divisor, evidence(prime, indices.len(), primes)));
                    found = true;
                    break;
                }
            }
            if !found {
                pieces.push((
                    search.remaining,
                    evidence(prime, search.leaves.len(), primes),
                ));
                return Ok(pieces);
            }
        }
    }
    let mut size = 1;
    while size <= search.leaves.len() / 2 {
        run.check()?;
        if let Some(divisor) = search.find(size, run)? {
            if let Some(progress) = progress.as_deref_mut() {
                progress(&divisor, &search.remaining)?;
            }
            pieces.push((divisor, evidence(prime, size, primes)));
        } else {
            size += 1;
        }
    }
    pieces.push((
        search.remaining,
        evidence(prime, search.leaves.len(), primes),
    ));
    Ok(pieces)
}
