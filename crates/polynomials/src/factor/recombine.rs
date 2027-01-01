//! Zassenhaus recombination, in increasing subset cardinality. The first
//! divisor found cannot split: a proper factor would have used fewer leaves.
//! After removing it, previously exhausted smaller sizes stay exhausted.

mod constant;
mod lattice;
mod log_derivative;

use lattice::Partition;

use super::{IrreducibilityEvidence, Piece, binomial, composition, eisenstein, lift, prime};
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
    fn plausible(
        &self,
        indices: &[usize],
        leading: &Integer,
        scaled_constant: &Integer,
        run: &Run,
    ) -> Result<bool, PolynomialError> {
        let mut degree = 0;
        for &index in indices {
            run.check()?;
            degree += self.leaves[index].degree().expect("monic lift");
        }
        let complement = self.remaining.degree().unwrap() - degree;
        if !self.possible[degree] || !self.possible[complement] {
            return Ok(false);
        }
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
        Ok(scaled_constant.divide_floor(&constant, run)?.1.is_zero())
    }

    fn extract(
        &mut self,
        indices: &[usize],
        run: &Run,
    ) -> Result<Option<IntegerPolynomial>, PolynomialError> {
        self.extract_retaining(indices, None, run)
    }

    fn extract_retaining(
        &mut self,
        indices: &[usize],
        lifted: Option<&mut Vec<IntegerPolynomial>>,
        run: &Run,
    ) -> Result<Option<IntegerPolynomial>, PolynomialError> {
        let leading = self.remaining.leading_coefficient();
        let scaled = self.remaining.coefficient(0).multiply(&leading, run)?;
        if !self.plausible(indices, &leading, &scaled, run)? {
            return Ok(None);
        }
        self.divide_candidate(indices, lifted, leading, run)
    }

    fn divide_candidate(
        &mut self,
        indices: &[usize],
        mut lifted: Option<&mut Vec<IntegerPolynomial>>,
        leading: Integer,
        run: &Run,
    ) -> Result<Option<IntegerPolynomial>, PolynomialError> {
        let candidate = if (1024..=4096).contains(&self.remaining.coefficients().len())
            && indices.len() > 1
            && let Some(modulus) = self.modulus.to_i64().filter(|&m| m <= 1 << 24)
        {
            lift::short_product(&leading, &self.leaves, indices, modulus as u64, run)?
        } else {
            let mut candidate = IntegerPolynomial::constant(leading);
            for &index in indices {
                run.check()?;
                candidate = lift::reduce(
                    &candidate.multiply_fast(&self.leaves[index], run)?,
                    &self.modulus,
                    run,
                )?;
            }
            candidate
        };
        let primitive = candidate.primitive_part(run)?;
        // A short lift may be narrower than the leading coefficient, whose
        // centered residue is then negative. The bounds of later lifts need
        // a positive leading coefficient on both sides of the split.
        let primitive = if primitive.leading_coefficient().is_negative() {
            primitive.negate()
        } else {
            primitive
        };
        match self.remaining.divide_exact_fast(&primitive, run) {
            Err(PolynomialError::NotDivisible) => return Ok(None),
            Err(failure) => return Err(failure),
            Ok(quotient) => self.remaining = quotient,
        }
        for &index in indices.iter().rev() {
            run.check()?;
            let leaf = self.leaves.remove(index);
            if let Some(lifted) = lifted.as_deref_mut() {
                lifted.push(leaf);
            }
        }
        if let Some(lifted) = lifted {
            lifted.reverse();
        }
        Ok(Some(primitive))
    }

    fn find(
        &mut self,
        size: usize,
        budget: &mut SubsetBudget,
        run: &Run,
    ) -> Result<Option<IntegerPolynomial>, PolynomialError> {
        let leading = self.remaining.leading_coefficient();
        let scaled = self.remaining.coefficient(0).multiply(&leading, run)?;
        let mut indices: Vec<_> = (0..size).collect();
        loop {
            run.check()?;
            // Of equal-sized complementary subsets try only the one with leaf zero.
            if size * 2 == self.leaves.len() && indices[0] != 0 {
                return Ok(None);
            }
            SubsetBudget::charge(&mut budget.scanned)?;
            if self.plausible(&indices, &leading, &scaled, run)? {
                SubsetBudget::charge(&mut budget.divisions)?;
                if let Some(divisor) =
                    self.divide_candidate(&indices, None, leading.clone(), run)?
                {
                    return Ok(Some(divisor));
                }
            }
            if !advance(&mut indices, self.leaves.len(), run)? {
                return Ok(None);
            }
        }
    }
}

// The cheap filters can reject millions of subsets of a highly split
// polynomial. Keep separate bounds for scanning and exact division, and
// replenish both after every extracted factor.
struct SubsetBudget {
    scanned: usize,
    divisions: usize,
}

impl SubsetBudget {
    fn new(large: bool) -> Self {
        Self {
            scanned: if large { 1 << 26 } else { usize::MAX },
            divisions: if large { 1 << 20 } else { usize::MAX },
        }
    }

    fn charge(remaining: &mut usize) -> Result<(), PolynomialError> {
        *remaining = remaining.checked_sub(1).ok_or(PolynomialError::Undecided)?;
        Ok(())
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
    if reduction.excludes_split() {
        return Ok(Some(IrreducibilityEvidence::DegreePatterns {
            primes: reduction.primes,
        }));
    }
    if log_derivative::excludes_every_split(input, &reduction.factors, &reduction.possible, run)? {
        return Ok(Some(evidence(prime, count, &reduction.primes)));
    }
    if lattice::comes_first(input)
        && let Partition::Pieces(pieces) =
            lattice::partition(input, &reduction.factors, &reduction.primes, run)?
        && let [(_, proof)] = pieces.as_slice()
    {
        return Ok(Some(proof.clone()));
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

enum EarlySplit {
    Complete(Vec<Piece>),
    Divisor(TrialSplit),
}

pub(super) fn split(
    input: IntegerPolynomial,
    first: Option<ModularPolynomial>,
    run: &Run,
    mut progress: Option<&mut super::Progress<'_>>,
) -> Result<Vec<Piece>, PolynomialError> {
    let (reduction, trial) = prime::choose_or_split(&input, first, run, |parts, possible| {
        // A highly split image can already provide a complete exact
        // factorization. Avoid factoring further modular images first.
        if parts.len() > 32
            && let Some(pieces) = trial_linear_factors(&input, parts, possible, run, &mut progress)?
        {
            return Ok(Some(EarlySplit::Complete(pieces)));
        }
        if input.coefficients().len() >= 512 && constant::applicable(&input, parts, run)? {
            return Ok(trial_split(&input, parts, possible, run)?.map(EarlySplit::Divisor));
        }
        Ok(None)
    })?;
    match trial {
        Some(EarlySplit::Complete(pieces)) => Ok(pieces),
        Some(EarlySplit::Divisor(trial)) => finish_trial(trial, &reduction, run, progress),
        None => split_with_reduction(input, &reduction, run, progress, false),
    }
}

pub(super) fn shortcut(
    input: &IntegerPolynomial,
    run: &Run,
) -> Result<Option<binomial::Outcome>, PolynomialError> {
    if input.coefficients().len() < 65 || input.coefficient(0).is_zero() {
        return Ok(None);
    }
    if let Some(proof) = eisenstein::certify(input, run)? {
        return Ok(Some(binomial::Outcome::Complete(vec![(
            input.clone(),
            proof,
        )])));
    }
    binomial::analyze(input, run)
}

pub(super) fn finish_shortcut(
    input: IntegerPolynomial,
    answer: binomial::Outcome,
    run: &Run,
    progress: Option<&mut super::Progress<'_>>,
) -> Result<Vec<Piece>, PolynomialError> {
    let pieces = match answer {
        binomial::Outcome::Complete(pieces) => pieces,
        binomial::Outcome::Divisor(divisor) => {
            let quotient = input.divide_exact(&divisor, run)?;
            let mut pieces = Vec::new();
            for child in [divisor, quotient] {
                let result = if child.degree() == Some(1) {
                    vec![(child, IrreducibilityEvidence::Linear)]
                } else if let Some(answer) = shortcut(&child, run)? {
                    finish_shortcut(child, answer, run, None)?
                } else {
                    split(child, None, run, None)?
                };
                pieces.extend(result);
            }
            pieces
        }
    };
    if let Some(report) = progress {
        let mut rest = input;
        for (factor, _) in &pieces[..pieces.len() - 1] {
            rest = rest.divide_exact(factor, run)?;
            report(factor, &rest)?;
        }
    }
    Ok(pieces)
}

fn degree_proof(reduction: &prime::Reduction) -> Option<IrreducibilityEvidence> {
    if reduction.factors.len() == 1 {
        Some(IrreducibilityEvidence::Modular {
            prime: reduction.factors[0].modulus().value(),
        })
    } else if reduction.excludes_split() {
        Some(IrreducibilityEvidence::DegreePatterns {
            primes: reduction.primes.clone(),
        })
    } else {
        None
    }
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
    if !(8..=1024).contains(&factors.len()) || input.degree() != Some(factors.len()) || !possible[1]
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
    if input.coefficients().len() < 49 || factors.len() > 1024 {
        return Ok(None);
    }
    // With many leaves, a short lift can still find a rational linear
    // factor without the precision needed to certify the other factors.
    let linear_only = factors.len() > 32;
    if linear_only && !factors.iter().any(|factor| factor.degree() == Some(1)) {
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
    let max_size = if linear_only { 1 } else { factors.len() / 2 };
    for size in 1..=max_size {
        let mut indices: Vec<_> = (0..size).collect();
        loop {
            run.check()?;
            if size * 2 == factors.len() && indices[0] != 0 {
                break;
            }
            if !linear_only || factors[indices[0]].degree() == Some(1) {
                if attempts == 512 {
                    return constant::split(search, factors, run);
                }
                attempts += 1;
                if let Some(split) = TrialSplit::extract(&mut search, factors, &indices, run)? {
                    return Ok(Some(split));
                }
            }
            if !advance(&mut indices, factors.len(), run)? {
                break;
            }
        }
    }
    constant::split(search, factors, run)
}

struct TrialSplit {
    left: IntegerPolynomial,
    right: IntegerPolynomial,
    lf: Vec<ModularPolynomial>,
    rf: Vec<ModularPolynomial>,
    left_certified: bool,
    right_certified: bool,
    lift: Option<InheritedLift>,
}

struct InheritedLift {
    modulus: Integer,
    left: Vec<IntegerPolynomial>,
    right: Vec<IntegerPolynomial>,
}

impl TrialSplit {
    fn extract(
        search: &mut Search<'_>,
        factors: &[ModularPolynomial],
        indices: &[usize],
        run: &Run,
    ) -> Result<Option<Self>, PolynomialError> {
        let keep = search.remaining.coefficients().len() >= 512;
        let mut lifted = Vec::new();
        let Some(left) = search.extract_retaining(indices, keep.then_some(&mut lifted), run)?
        else {
            return Ok(None);
        };
        let right = std::mem::replace(&mut search.remaining, IntegerPolynomial::zero());
        let mut split = Self::new(left, right, factors, indices);
        if keep {
            split.lift = Some(InheritedLift {
                modulus: search.modulus.clone(),
                left: lifted,
                right: std::mem::take(&mut search.leaves),
            });
        }
        Ok(Some(split))
    }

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
            lift: None,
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
    reduction: &prime::Reduction,
    run: &Run,
    mut progress: Option<&mut super::Progress<'_>>,
    child: bool,
) -> Result<Vec<Piece>, PolynomialError> {
    if let Some(proof) = degree_proof(reduction) {
        return Ok(vec![(input, proof)]);
    }
    let (factors, possible, primes) = (
        &reduction.factors[..],
        &reduction.possible[..],
        &reduction.primes[..],
    );
    let prime = factors[0].modulus().value();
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
    if let Some(trial) = trial_split(&input, factors, possible, run)? {
        return finish_trial(trial, reduction, run, progress);
    }
    let refined;
    let reduction = if child && input.coefficients().len() >= 49 && reduction.primes.len() < 3 {
        let mut next = reduction.clone();
        prime::refine(&input, &mut next, run)?;
        if let Some(proof) = degree_proof(&next) {
            return Ok(vec![(input, proof)]);
        }
        refined = next;
        &refined
    } else {
        reduction
    };
    let (factors, possible, primes) = (
        &reduction.factors[..],
        &reduction.possible[..],
        &reduction.primes[..],
    );
    let prime = factors[0].modulus().value();
    if let Some((search, masks)) = log_derivative::small_candidates(&input, factors, possible, run)?
    {
        if masks.is_empty() {
            return Ok(vec![(input, evidence(prime, factors.len(), primes))]);
        }
        if let Some(trial) = split_from_masks(search, &masks, factors, run)? {
            return finish_trial(trial, reduction, run, progress);
        }
    }
    let mut lattice_pending = !lattice::comes_first(&input);
    let first = if lattice_pending {
        Partition::Unknown
    } else {
        lattice::partition(&input, factors, primes, run)?
    };
    let groups = match first {
        Partition::Pieces(pieces) => {
            report_pieces(input, &pieces, &mut progress, run)?;
            return Ok(pieces);
        }
        Partition::Groups(groups) => Some(groups),
        Partition::Unknown => None,
    };
    let mut grouped = groups.is_some();
    // Every factor is a union of groups, so the search can take each group
    // as one leaf.
    let count = groups.as_ref().map_or(factors.len(), Vec::len);
    // The number of modular factors of a divisor found from `size` leaves.
    let leaf_count = |divisor: &IntegerPolynomial, size: usize, grouped: bool| {
        if grouped {
            Ok(modular_divisors(divisor, factors, run)?.len())
        } else {
            Ok::<_, PolynomialError>(size)
        }
    };
    let large = input.degree().is_some_and(|degree| degree > 512);
    let filter_bits = if log_derivative::applicable(input.degree().unwrap_or(0), count) {
        24
    } else {
        0
    };
    let (modulus, mut leaves) = lift::lift(&input, factors, filter_bits, run)?;
    if let Some(groups) = &groups {
        leaves = merge_leaves(&leaves, groups, &modulus, run)?;
    }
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
                    let size = leaf_count(&divisor, indices.len(), grouped)?;
                    pieces.push((divisor, evidence(prime, size, primes)));
                    if let Some(answer) = binomial::analyze(&search.remaining, run)? {
                        pieces.extend(finish_shortcut(search.remaining, answer, run, progress)?);
                        return Ok(pieces);
                    }
                    found = true;
                    break;
                }
            }
            if !found {
                let size = leaf_count(&search.remaining, search.leaves.len(), grouped)?;
                pieces.push((search.remaining, evidence(prime, size, primes)));
                return Ok(pieces);
            }
        }
    }
    let mut size = 1;
    let mut budget = SubsetBudget::new(large);
    while size <= search.leaves.len() / 2 {
        run.check()?;
        if lattice_pending && subsets(search.leaves.len(), size) > SUBSETS_BEFORE_LATTICE {
            lattice_pending = false;
            let rest = modular_divisors(&search.remaining, factors, run)?;
            match lattice::partition(&search.remaining, &rest, primes, run)? {
                Partition::Pieces(found) => {
                    report_pieces(search.remaining, &found, &mut progress, run)?;
                    pieces.extend(found);
                    return Ok(pieces);
                }
                Partition::Groups(groups) => {
                    // The leaves are in the order of their modular factors.
                    search.leaves = merge_leaves(&search.leaves, &groups, &search.modulus, run)?;
                    grouped = true;
                    size = 1;
                    continue;
                }
                Partition::Unknown => {}
            }
        }
        if let Some(divisor) = search.find(size, &mut budget, run)? {
            if let Some(progress) = progress.as_deref_mut() {
                progress(&divisor, &search.remaining)?;
            }
            let found = leaf_count(&divisor, size, grouped)?;
            pieces.push((divisor, evidence(prime, found, primes)));
            if let Some(answer) = binomial::analyze(&search.remaining, run)? {
                pieces.extend(finish_shortcut(search.remaining, answer, run, progress)?);
                return Ok(pieces);
            }
            budget = SubsetBudget::new(large);
        } else {
            size += 1;
        }
    }
    let size = leaf_count(&search.remaining, search.leaves.len(), grouped)?;
    pieces.push((search.remaining, evidence(prime, size, primes)));
    Ok(pieces)
}

/// Subsets of one size from which a lattice is tried first. Scanning a
/// million takes about as long as a lattice for forty modular factors.
const SUBSETS_BEFORE_LATTICE: usize = 1 << 20;

/// The number of subsets with `size` of `count` elements, if it fits.
fn subsets(count: usize, size: usize) -> usize {
    (0..size).fold(1usize, |total, index| {
        total.saturating_mul(count - index) / (index + 1)
    })
}

/// The modular factors that divide the image of `divisor`, in their order.
fn modular_divisors(
    divisor: &IntegerPolynomial,
    factors: &[ModularPolynomial],
    run: &Run,
) -> Result<Vec<ModularPolynomial>, PolynomialError> {
    let image = ModularPolynomial::from_integer_polynomial(divisor, factors[0].modulus());
    let mut result = Vec::new();
    for factor in factors {
        if image.divide_with_remainder(factor, run)?.1.is_zero() {
            result.push(factor.clone());
        }
    }
    Ok(result)
}

/// Reports all but the last of the pieces of `input`, each with the rest.
fn report_pieces(
    input: IntegerPolynomial,
    pieces: &[Piece],
    progress: &mut Option<&mut super::Progress<'_>>,
    run: &Run,
) -> Result<(), PolynomialError> {
    if let Some(report) = progress.as_deref_mut() {
        let mut rest = input;
        for (part, _) in &pieces[..pieces.len() - 1] {
            rest = rest.divide_exact_fast(part, run)?;
            report(part, &rest)?;
        }
    }
    Ok(())
}

/// The products of the leaves in each group.
fn merge_leaves(
    leaves: &[IntegerPolynomial],
    groups: &[Vec<usize>],
    modulus: &Integer,
    run: &Run,
) -> Result<Vec<IntegerPolynomial>, PolynomialError> {
    let mut merged = Vec::with_capacity(groups.len());
    for group in groups {
        let mut product = leaves[group[0]].clone();
        for &index in &group[1..] {
            run.check()?;
            product = lift::reduce(&product.multiply_fast(&leaves[index], run)?, modulus, run)?;
        }
        merged.push(product);
    }
    Ok(merged)
}

fn finish_trial(
    trial: TrialSplit,
    parent: &prime::Reduction,
    run: &Run,
    mut progress: Option<&mut super::Progress<'_>>,
) -> Result<Vec<Piece>, PolynomialError> {
    let TrialSplit {
        left,
        right,
        lf,
        rf,
        left_certified,
        right_certified,
        lift,
    } = trial;
    let (left_lift, right_lift) = lift.map_or((None, None), |lift| {
        (
            Some((lift.modulus.clone(), lift.left)),
            Some((lift.modulus, lift.right)),
        )
    });
    let prime = parent.factors[0].modulus().value();
    // Child progress reports a remainder local to that child. Keep the
    // untouched right child in the reported remainder until its turn.
    let report_progress = progress.is_some();
    let mut report_left = |factor: &IntegerPolynomial, rest: &IntegerPolynomial| {
        if let Some(report) = progress.as_deref_mut() {
            let remaining = rest.multiply_fast(&right, run)?;
            report(factor, &remaining)?;
        }
        Ok(())
    };
    let callback = report_progress.then_some(&mut report_left as &mut super::Progress<'_>);
    let mut pieces = if left_certified {
        vec![(left, evidence(prime, lf.len(), &parent.primes))]
    } else {
        finish_child(left, lf, parent, left_lift, run, callback)?
    };
    if let Some(report) = progress.as_deref_mut() {
        report(&pieces.last().expect("nonconstant split").0, &right)?;
    }
    if right_certified {
        pieces.push((right, evidence(prime, rf.len(), &parent.primes)));
    } else {
        pieces.extend(finish_child(right, rf, parent, right_lift, run, progress)?);
    }
    Ok(pieces)
}

fn finish_child(
    input: IntegerPolynomial,
    factors: Vec<ModularPolynomial>,
    parent: &prime::Reduction,
    lift: Option<(Integer, Vec<IntegerPolynomial>)>,
    run: &Run,
    progress: Option<&mut super::Progress<'_>>,
) -> Result<Vec<Piece>, PolynomialError> {
    if input.coefficients().len() >= 65
        && let Some(answer) = shortcut(&input, run)?
    {
        return finish_shortcut(input, answer, run, progress);
    }
    let prime = factors[0].modulus().value();
    let reduction = prime::restrict(
        &input,
        factors,
        &parent.possible,
        &parent.primes,
        &parent.alternatives,
        run,
    )?;
    if let Some(proof) = degree_proof(&reduction) {
        return Ok(vec![(input, proof)]);
    }
    if let Some((modulus, leaves)) = lift
        && reduction.factors[0].modulus().value() == prime
    {
        // Hensel uniqueness on the two exact divisors identifies their
        // monic lifts with the two subsets of the parent's lifted leaves.
        // An exhaustive constant test can exclude every proper subset
        // without lifting the child again or computing another mod-p basis.
        if constant::excludes_split(&input, &modulus, &leaves, &reduction.possible, run)? {
            return Ok(vec![(
                input,
                evidence(prime, leaves.len(), &reduction.primes),
            )]);
        }
        if constant::applicable(&input, &reduction.factors, run)? {
            let search = Search {
                modulus,
                possible: &reduction.possible,
                leaves,
                remaining: input.clone(),
            };
            if let Some(trial) = constant::split(search, &reduction.factors, run)? {
                return finish_trial(trial, &reduction, run, progress);
            }
        }
    }
    split_with_reduction(input, &reduction, run, progress, true)
}
