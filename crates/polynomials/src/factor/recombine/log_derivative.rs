//! Filter Zassenhaus subsets by an additive log derivative. If G divides F
//! in Z[x], F G'/G is integral and equals the sum of the lifted leaves'
//! contributions modulo the lift modulus. Its leading coefficients are
//! bounded by the Mahler measure of F, so most subsets can be ruled out
//! without multiplying any lifted factors.

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::Search;
use crate::{IntegerPolynomial, PolynomialError};

pub(super) fn applicable(degree: usize, count: usize) -> bool {
    degree <= 256 && (14..=32).contains(&count)
}

// Use a linear combination rather than one coefficient: a single trace
// can vanish identically (for example, for even factors).
const WEIGHTS: [u64; 11] = [2, 5, 7, 3, 6, 1, 5, 3, 7, 6, 2];

fn signature_bound(f: &[Integer], width: usize, run: &Run) -> Result<Integer, PolynomialError> {
    let n = f.len() - 1;
    // Each coefficient of FG'/G is the sum of deg(G) products
    // formed by removing one root from F. The coefficient j places
    // below the top is bounded by deg(G) * binom(n-1, j) * M(F).
    // Use deg(G) <= n and M(F) <= ||F||_1 throughout.
    let mut binomial = 1u128;
    let mut bound = 0u128;
    for (j, &weight) in WEIGHTS[..width].iter().enumerate() {
        bound += u128::from(weight) * binomial;
        binomial = binomial * (n - 1 - j) as u128 / (j + 1) as u128;
    }
    let norm = f.iter().fold(Integer::ZERO, |norm, c| norm.add(&c.abs()));
    let mahler = norm.multiply(&Integer::from_i128((bound * n as u128) as i128), run)?;
    if width > 8 {
        return Ok(mahler);
    }

    // If |a_{n-i}/a_n| <= (R/2)^i for each i > 0, the leading
    // term dominates the geometric sum of the others outside |x| <= R.
    // Use a power of two for R, so evaluating the coefficient bounds below
    // uses shifts. A zero coefficient imposes no constraint.
    let lead = f[n].bit_length();
    let mut radius_bits = 1;
    for i in 1..=n {
        run.check()?;
        let bits = f[n - i].bit_length();
        if bits != 0 {
            radius_bits = radius_bits.max(1 + (bits + 1).saturating_sub(lead).div_ceil(i as u64));
        }
    }
    // FG'/G = F times the sum of 1/(x-r) over roots r of G. The
    // coefficient j below the top is a sum of a_{n-j+k} * sum r^k.
    let mut total = Integer::ZERO;
    for (j, &weight) in WEIGHTS[..width].iter().enumerate() {
        let mut coefficient_bound = Integer::ZERO;
        for k in 0..=j {
            coefficient_bound =
                coefficient_bound.add(&f[n - j + k].abs().shift_left(k as u64 * radius_bits));
        }
        total = total.add(&coefficient_bound.multiply(&Integer::from_u64(weight * n as u64), run)?);
    }
    Ok(mahler.min(total))
}

/// A low-precision lift and every proper split that could satisfy the
/// coefficient bound. A surviving subset may already reconstruct an
/// exact divisor. No survivors proves irreducibility without the full
/// coefficient bound; a surviving subset that fails division proves
/// nothing (the lift may simply be too short to reconstruct it).
pub(super) fn small_candidates<'a>(
    f: &IntegerPolynomial,
    factors: &[crate::ModularPolynomial],
    possible: &'a [bool],
    run: &Run,
) -> Result<Option<(Search<'a>, Vec<u64>)>, PolynomialError> {
    let n = f.coefficients().len() - 1;
    let count = factors.len();
    if !(32..=4096).contains(&n) || count > 32 {
        return Ok(None);
    }
    let width = if count < 14 { 4 } else { 6 };
    let bound =
        signature_bound(f.coefficients(), width, run)?.shift_left((count as u64 + 5).max(18));
    let (modulus, leaves) = super::lift::lift_above(f, factors, &bound, run)?;
    let search = Search {
        modulus,
        leaves,
        possible,
        remaining: f.clone(),
    };
    let Some(filter) = Filter::with_bound(&search, width, run)? else {
        return Ok(None);
    };
    let Some(mut candidates) = filter.subsets(run)? else {
        return Ok(None);
    };
    candidates.retain(|&mask| {
        let degree = factors
            .iter()
            .enumerate()
            .filter(|(i, _)| mask & (1 << i) != 0)
            .map(|(_, factor)| factor.degree().expect("nonconstant factor"))
            .sum::<usize>();
        possible[degree] && possible[n - degree]
    });
    Ok(Some((search, candidates)))
}

pub(super) fn excludes_every_split(
    f: &IntegerPolynomial,
    factors: &[crate::ModularPolynomial],
    possible: &[bool],
    run: &Run,
) -> Result<bool, PolynomialError> {
    Ok(small_candidates(f, factors, possible, run)?.is_some_and(|(_, masks)| masks.is_empty()))
}

pub(super) struct Filter {
    signature: Vec<u64>,
    radius: u64,
}

impl Filter {
    pub(super) fn new(search: &Search<'_>, run: &Run) -> Result<Option<Self>, PolynomialError> {
        let f = search.remaining.coefficients();
        let n = f.len() - 1;
        let count = search.leaves.len();
        if !applicable(n, count) {
            return Ok(None);
        }
        Self::with_bound(search, WEIGHTS.len().min(n), run)
    }

    fn with_bound(
        search: &Search<'_>,
        width: usize,
        run: &Run,
    ) -> Result<Option<Self>, PolynomialError> {
        let f = search.remaining.coefficients();
        let n = f.len() - 1;
        let count = search.leaves.len();
        let bound = signature_bound(f, width, run)?;
        let radius = bound.shift_left(64).divide_floor(&search.modulus, run)?.0;
        // Rounding each normalized residue down perturbs any sum by less
        // than the number of summands. Include that error on both sides.
        let Some(radius) = radius.to_i64() else {
            return Ok(None);
        };
        let radius = radius as u64 + count as u64 + 1;
        if radius > (1 << 47) {
            return Ok(None);
        }
        let mut signature = Vec::with_capacity(count);
        for leaf in &search.leaves {
            run.check()?;
            let residue = contribution(leaf, &f[n + 1 - width..], width, &search.modulus, run)?;
            let fraction = residue.shift_left(64).divide_floor(&search.modulus, run)?.0;
            signature.push(fraction.magnitude_limbs().first().copied().unwrap_or(0));
        }
        Ok(Some(Self { signature, radius }))
    }

    /// Return every proper subset passing the bound, in size order. A
    /// crowded filter declines, leaving the exhaustive search unchanged.
    pub(super) fn subsets(&self, run: &Run) -> Result<Option<Vec<u64>>, PolynomialError> {
        let split = self.signature.len() / 2;
        let left = sums(&self.signature[..split], run)?;
        let mut right: Vec<_> = sums(&self.signature[split..], run)?
            .into_iter()
            .enumerate()
            .map(|(mask, sum)| (sum, mask as u64))
            .collect();
        right.sort_unstable();
        let mut candidates = Vec::new();
        let full = (1u64 << self.signature.len()) - 1;
        for (mask, sum) in left.into_iter().enumerate() {
            if mask % 128 == 0 {
                run.check()?;
            }
            let low = sum.wrapping_neg().wrapping_sub(self.radius);
            let high = sum.wrapping_neg().wrapping_add(self.radius);
            let first = right.partition_point(|&(value, _)| value < low);
            let last = right.partition_point(|&(value, _)| value <= high);
            let ranges = if low <= high {
                [&right[first..last], &right[..0]]
            } else {
                [&right[first..], &right[..last]]
            };
            for &(.., other) in ranges.into_iter().flatten() {
                let mask = mask as u64 | (other << split);
                // Complements represent the same split. Always keep at
                // least the subset with fewer leaves.
                if mask != 0 && mask != full {
                    let complement = full ^ mask;
                    let a = (mask.count_ones(), mask);
                    let b = (complement.count_ones(), complement);
                    if a <= b {
                        candidates.push(mask);
                        if candidates.len() > 1024 {
                            return Ok(None);
                        }
                    }
                }
            }
        }
        candidates.sort_unstable_by_key(|&mask| (mask.count_ones(), mask));
        Ok(Some(candidates))
    }

    pub(super) fn remove(&mut self, indices: &[usize]) {
        for &index in indices.iter().rev() {
            self.signature.remove(index);
        }
    }
}

fn sums(weights: &[u64], run: &Run) -> Result<Vec<u64>, PolynomialError> {
    let mut sums: Vec<u64> = vec![0; 1 << weights.len()];
    for mask in 1..sums.len() {
        if mask % 256 == 0 {
            run.check()?;
        }
        sums[mask] = sums[mask & (mask - 1)].wrapping_add(weights[mask.trailing_zeros() as usize]);
    }
    Ok(sums)
}

fn contribution(
    leaf: &IntegerPolynomial,
    leading: &[Integer],
    width: usize,
    modulus: &Integer,
    run: &Run,
) -> Result<Integer, PolynomialError> {
    let d = leaf.coefficients().len() - 1;
    // For the reversed monic leaf R, expand T = (d R - z R') / R.
    // The coefficient of x^(n-1-j) in F leaf'/leaf comes from degree j
    // of reverse(F)*T. All operations are in the prime-power ring.
    let mut trace: Vec<Integer> = Vec::with_capacity(width);
    let mut signature = Integer::ZERO;
    for j in 0..width {
        let mut next = if j <= d {
            leaf.coefficients()[d - j].multiply(&Integer::from_u64((d - j) as u64), run)?
        } else {
            Integer::ZERO
        };
        for k in 1..=j.min(d) {
            next = next.subtract(&leaf.coefficients()[d - k].multiply(&trace[j - k], run)?);
        }
        trace.push(next.divide_floor(modulus, run)?.1);
        let mut coefficient = Integer::ZERO;
        for k in 0..=j {
            coefficient = coefficient.add(&leading[width - 1 - k].multiply(&trace[j - k], run)?);
        }
        signature = signature.add(&coefficient.multiply(&Integer::from_u64(WEIGHTS[j]), run)?);
    }
    Ok(signature.divide_floor(modulus, run)?.1)
}
